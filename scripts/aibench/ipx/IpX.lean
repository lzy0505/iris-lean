import Lean
/-!
`ipx`: stepwise, self-repairing proof script runner.

usage: ipx request.json    (prints one JSON object on the last stdout line)
request:
  { "file": str, "module": str, "prefix": str,      -- file text before the declaration
    "decl": str,                                    -- declaration text with `by sorry` holes
    "holes": [[a,b], ..],                           -- byte ranges of the `by sorry`s inside decl
    "candidates": [[script per hole], ..],          -- tactic scripts (column 0)
    "closers": [str], "preps": [str], "alts": {kw: [template]},
    "aliases": {name: [fullname]}, "maxRepairs": n, "repair": bool }
-/
open Lean Elab Meta

namespace IpX

structure Edit where
  start : Nat
  stop : Nat
  text : String

structure Failure where
  line : Nat
  src : String
  msg : String
  state : String
  lemmas : String := ""
  deriving Inhabited

structure Cfg where
  script : String
  fileMap : FileMap
  pmctx : Parser.ParserModuleContext
  closers : Array String
  preps : Array String
  alts : Array (String × Array String)
  aliases : Std.HashMap String (Array String)
  nameIndex : Std.HashMap String (Array Name)
  tokIndex : Std.HashMap String (Array Name)
  maxRepairs : Nat
  repair : Bool
  /-- heartbeat budget (in thousands) of a search closer -/
  searchHb : Nat := 20000
  /-- wall-clock time (ms) at which automatic repairs stop being attempted for this script -/
  repairDeadline : Nat := 0
  /-- error recovery: drop a failing step when the rest of the script works without it -/
  skipRepair : Bool := true
  /-- error recovery: after a failing `have h : T := proof`, keep checking with `h` assumed -/
  assumeHave : Bool := true
  /-- (set while a speculative continuation runs: no nested speculation) -/
  speculating : Bool := false

structure RunState where
  edits : Array Edit := #[]
  notes : Array String := #[]
  fails : Array Failure := #[]
  nrepair : Nat := 0
  failed : Bool := false
  /-- a partially repaired step: (new source, its error) -/
  partial? : Option (String × String) := none

abbrev EngM := ReaderT Cfg <| StateRefT RunState Tactic.TacticM

/-- time (ms) per engine activity, for profiling -/
initialize profRef : IO.Ref (Array (String × Nat)) ← IO.mkRef #[]

def profMark (k : String) (t : Nat) : IO Nat := do
  let now ← IO.monoMsNow
  profRef.modify fun a =>
    match a.findIdx? (·.1 == k) with
    | some i => a.modify i fun (k, v) => (k, v + (now - t))
    | none => a.push (k, now - t)
  return now

def timed {α} (k : String) (act : EngM α) : EngM α := do
  let t0 ← IO.monoMsNow
  try act finally
    let t1 ← IO.monoMsNow
    profRef.modify fun a =>
      match a.findIdx? (·.1 == k) with
      | some i => a.modify i fun (k, v) => (k, v + (t1 - t0))
      | none => a.push (k, t1 - t0)

def parseSeq (pmctx : Parser.ParserModuleContext) (input : String) : Except String Syntax :=
  let p := Parser.andthenFn Parser.whitespace Parser.Tactic.tacticSeq.fn
  let ictx := Parser.mkInputContext input "<script>"
  let s := p.run ictx pmctx (Parser.getTokenTable pmctx.env) (Parser.mkParserState input)
  if !s.allErrors.isEmpty then .error (s.toErrorMsg ictx)
  else if ictx.atEnd s.pos then .ok s.stxStack.back
  else .error ((s.mkError "end of input").toErrorMsg ictx)

partial def findKind? (k : SyntaxNodeKind) (stx : Syntax) : Option Syntax :=
  if stx.getKind == k then some stx else
  match stx with
  | .node _ _ args => args.findSome? (findKind? k)
  | _ => none

def seqItems (seq : Syntax) : Array Syntax :=
  let seq := (findKind? ``Parser.Tactic.tacticSeq seq).getD seq
  let inner := seq[0]
  if inner.getKind == ``Parser.Tactic.tacticSeq1Indented then inner[0].getSepArgs
  else if inner.getKind == ``Parser.Tactic.tacticSeqBracketed then inner[1].getSepArgs
  else #[seq]

def stxRange (stx : Syntax) : Nat × Nat :=
  ((stx.getPos?.getD 0).byteIdx, (stx.getTailPos?.getD 0).byteIdx)

def sub (s : String) (a b : Nat) : String :=
  String.Pos.Raw.extract s ⟨a⟩ ⟨b⟩

def ppState : Tactic.TacticM String := do
  let gs ← Tactic.getUnsolvedGoals
  if gs.isEmpty then return "no goals"
  let fs ← gs.mapM fun g => Meta.ppGoal g
  return (Format.joinSep fs (Format.line ++ Format.line)).pretty 110

/-- Collect tactic infos. -/
partial def collectTI (t : InfoTree) (acc : Array TacticInfo) : Array TacticInfo :=
  match t with
  | .context _ t => collectTI t acc
  | .node i cs =>
    let acc := match i with
      | .ofTacticInfo ti => acc.push ti
      | _ => acc
    cs.foldl (fun acc c => collectTI c acc) acc
  | .hole _ => acc

def isWrapperKind (k : SyntaxNodeKind) : Bool :=
  k == ``Parser.Tactic.tacticSeq || k == ``Parser.Tactic.tacticSeq1Indented ||
  k == ``Parser.Tactic.tacticSeqBracketed || k == nullKind || k == ``Parser.Tactic.paren ||
  k == ``cdot

/-- state before the innermost source tactic containing `pos` (from the info trees). -/
def innerState? (pos : String.Pos.Raw) : Tactic.TacticM (Option (String × Nat)) := do
  let trees := (← getInfoState).trees
  let infos := trees.foldl (fun acc t => collectTI t acc) #[]
  let mut best : Option (TacticInfo × String.Pos.Raw × String.Pos.Raw) := none
  for ti in infos do
    if isWrapperKind ti.stx.getKind then continue
    let some s := ti.stx.getPos? (canonicalOnly := true) | continue
    let some e := ti.stx.getTailPos? (canonicalOnly := true) | continue
    unless s ≤ pos && pos ≤ e do continue
    match best with
    | none => best := some (ti, s, e)
    | some (_, bs, be) => if s > bs || (s == bs && e > be) then best := some (ti, s, e)
  let some (ti, s, _) := best | return none
  if ti.goalsBefore.isEmpty then return none
  let str ← withMCtx ti.mctxBefore do
    let fs ← ti.goalsBefore.mapM fun g => Meta.ppGoal g
    return (Format.joinSep fs (Format.line ++ Format.line)).pretty 110
  return some (str, s.byteIdx)

/-- The source tactic strictly inside bytes `(a, b]` that was started last (when a multi-line step fails
without a usable error position, this is where it stopped): its state before, and its start. -/
def lastStarted? (a b : Nat) : Tactic.TacticM (Option (String × Nat)) := do
  let trees := (← getInfoState).trees
  let infos := trees.foldl (fun acc t => collectTI t acc) #[]
  let mut best : Option (TacticInfo × String.Pos.Raw × String.Pos.Raw) := none
  if (← IO.getEnv "IPX_DEBUG").isSome then
    for ti in infos do
      IO.eprintln s!"TI {ti.stx.getKind} {ti.stx.getPos? (canonicalOnly := true) |>.map (·.byteIdx)} {ti.stx.getTailPos? (canonicalOnly := true) |>.map (·.byteIdx)} range ({a},{b}]"
  for ti in infos do
    if isWrapperKind ti.stx.getKind then continue
    let some s := ti.stx.getPos? (canonicalOnly := true) | continue
    let some e := ti.stx.getTailPos? (canonicalOnly := true) | continue
    unless s.byteIdx > a && e.byteIdx ≤ b do continue
    match best with
    | none => best := some (ti, s, e)
    | some (_, bs, be) => if s > bs || (s == bs && e < be) then best := some (ti, s, e)
  let some (ti, s, _) := best | return none
  if ti.goalsBefore.isEmpty then return none
  let str ← withMCtx ti.mctxBefore do
    let fs ← ti.goalsBefore.mapM fun g => Meta.ppGoal g
    return (Format.joinSep fs (Format.line ++ Format.line)).pretty 110
  return some (str, s.byteIdx)

structure StepErr where
  msg : String
  pos? : Option String.Pos.Raw
  endPos? : Option String.Pos.Raw := none

/-- Run a tactic; `none` on success, else the error (state is restored). -/
def tryTac (stx : Syntax) (maxHb : Nat := 0) (keepLog : Bool := false) : Tactic.TacticM (Option StepErr) := do
  let b ← Tactic.saveState
  Core.resetMessageLog
  modifyInfoState fun s => { s with trees := {} }
  let run : Tactic.TacticM Unit := Tactic.withoutRecover <| withCurrHeartbeats do
    Tactic.evalTactic stx
    Term.synthesizeSyntheticMVarsNoPostponing
  let run := if maxHb == 0 then run else
    withTheReader Core.Context (fun c => { c with maxHeartbeats := maxHb * 1000 }) run
  let r ← tryCatchRuntimeEx (do run; pure none) fun e => do
    let m ← try e.toMessageData.toString catch _ => pure "error"
    pure (some { msg := m, pos? := e.getRef.getPos?, endPos? := e.getRef.getTailPos? : StepErr })
  let log ← Core.getMessageLog
  let r ← match r with
    | some e =>
      -- an abort exception: the real error was logged
      if (e.msg.splitOn "internal exception").length > 1 || e.msg.isEmpty then
        match log.toList.find? (·.severity == .error) with
        | some m => pure (some { e with msg := (← m.data.toString) })
        | none => pure (some e)
      else pure (some e)
    | none =>
      match log.toList.find? (·.severity == .error) with
      | some m => pure (some { msg := (← m.data.toString), pos? := none : StepErr })
      | none => pure none
  if r.isSome then
    b.restore (restoreInfo := false)
  unless keepLog && r.isNone do Core.resetMessageLog
  return r

def lineOf (cfg : Cfg) (byte : Nat) : Nat := (cfg.fileMap.toPosition ⟨byte⟩).line
def colOf (cfg : Cfg) (byte : Nat) : Nat := (cfg.fileMap.toPosition ⟨byte⟩).column

def dedent (s : String) (c : Nat) : String :=
  let ls := s.splitOn "\n"
  "\n".intercalate (ls.mapIdx fun i l =>
    if i == 0 then l else
      let n := (l.takeWhile (· == ' ')).length
      (l.drop (min n c)).toString)

def reindent (s : String) (c : Nat) : String :=
  let pad := "".pushn ' ' c
  let ls := s.splitOn "\n"
  "\n".intercalate (ls.mapIdx fun i l => if i == 0 then l else pad ++ l)

def firstWord (s : String) : String :=
  ((s.trimAsciiStart.toString.splitOn " ").headD "").takeWhile (fun c => c != '\n') |>.toString

/-- Try a tactic text (column 0) atomically. -/
def tryText (text : String) (maxHb : Nat := 15000) : EngM Bool := do
  let cfg ← read
  match parseSeq cfg.pmctx text with
  | .error _ => return false
  | .ok stx => return (← tryTac stx maxHb).isNone

/-- Like `tryText` but returns the error. -/
def tryTextErr (text : String) (maxHb : Nat := 15000) : EngM (Option StepErr) := do
  let cfg ← read
  match parseSeq cfg.pmctx text with
  | .error e => return some { msg := e, pos? := none }
  | .ok stx => tryTac stx maxHb

/-- The script of a `Try this:` suggestion in a message, if any. -/
def tryThisScript (msg : String) : Option String := Id.run do
  let parts := msg.splitOn "[apply] "
  if parts.length < 2 then return none
  let ls := (parts[1]!).splitOn "\n"
  let rest := ls.tail!.takeWhile fun l => !l.trimAscii.isEmpty
  let ind := rest.foldl (fun m l => min m (l.takeWhile (· == ' ')).length) 1000
  let out := ls.head! :: rest.map fun l => (l.drop ind).toString
  let txt := "\n".intercalate out
  if txt.trimAscii.isEmpty then none else some txt

/-- A reported proof script may reorder goals with `pick_goal` (Batteries), which the file being edited
need not import. Replay the script and express every reordering with core `rotate_left`; the result is
only valid when the script's goals are the only goals, so it is wrapped in a `·` block.
Pre: the goals are exactly the goal the script proves. The tactic state is restored. -/
def portableScript (script : String) : EngM (Option String) := do
  let cfg ← read
  let needs := (script.splitOn "pick_goal").length > 1 || (script.splitOn "rotate_").length > 1
  unless needs do return some script
  let .ok seq := parseSeq cfg.pmctx script | return none
  let b ← Tactic.saveState
  let mut lnew : List MVarId := ← Tactic.getGoals
  let mut out : Array String := #[]
  let mut okAll := true
  for it in seqItems seq do
    let (a, e) := stxRange it
    let src := sub script a e
    let isPerm := src.startsWith "pick_goal" || src.startsWith "rotate_left" || src.startsWith "rotate_right"
    let gs ← Tactic.getGoals
    if isPerm then
      if (← tryTac it).isSome then okAll := false; break
      continue
    let some h := (← Tactic.getUnsolvedGoals).head? | okAll := false; break
    let some idx := lnew.findIdx? (· == h) | okAll := false; break
    if idx > 0 then
      out := out.push s!"rotate_left {idx}"
      lnew := lnew.rotateLeft idx
    if (← tryTac it).isSome then okAll := false; break
    let gs' ← Tactic.getGoals
    let children := gs'.filter fun g => !gs.contains g
    lnew := children ++ lnew.tail!
    out := out.push src
  b.restore
  unless okAll do return none
  let body := "\n".intercalate out.toList
  return some ("· " ++ reindent body 2)

/-- Run a closer on the main goal (the only goal). `some text` = the goal is closed and `text` is what to
write into the script.  A closer containing `?` that reports a `Try this` script (a search tactic that
prints the proof it found) is replaced by that script, so that the final proof does not rerun the search.
On failure the state is restored. -/
def runCloser (c : String) : EngM (Option String) := do
  let cfg ← read
  let b ← Tactic.saveState
  if !c.contains '?' then
    if ← tryText c then
      if (← Tactic.getUnsolvedGoals).isEmpty then return some c
      b.restore
    return none
  match parseSeq cfg.pmctx c with
  | .error _ => return none
  | .ok stx =>
    Core.resetMessageLog
    if (← tryTac stx cfg.searchHb (keepLog := true)).isSome then return none
    let log ← Core.getMessageLog
    Core.resetMessageLog
    let closed := (← Tactic.getUnsolvedGoals).isEmpty
    b.restore
    unless closed do return none
    for m in log.toList do
      if let some script0 := tryThisScript (← m.data.toString) then
        let some script ← portableScript script0 | continue
        if (script.splitOn "pick_goal").length > 1 then continue
        if ← tryText script then
          if (← Tactic.getUnsolvedGoals).isEmpty then return some script
          b.restore
    return none

/-- Search closers that use the lemmas named in `src` (a failing step and what follows it in its block):
the script says which lemmas matter; the finishing tactic works out how to apply them. -/
def hintedClosers (src : String) : EngM (Array String) := do
  let cfg ← read
  unless cfg.closers.any (·.startsWith "ibubble") do return #[]
  let toks := (src.split (fun c => !(c.isAlphanum || c == '_' || c == '.' || c == '\'' || c.toNat > 127))).toList.map (·.toString)
  let mut names : Array String := #[]
  let mut rules : Array String := #[]
  for tk in toks.eraseDups do
    if rules.size ≥ 6 then break
    let tk := if tk.endsWith ".mp" then (tk.dropEnd 3).toString else if tk.endsWith ".mpr" then (tk.dropEnd 4).toString
      else if tk.endsWith ".1" || tk.endsWith ".2" then (tk.dropEnd 2).toString else tk
    if tk.length < 3 || !tk.any Char.isAlpha || names.contains tk then continue
    let cands ← try resolveGlobalName tk.toName catch _ => pure []
    let some (c, _) := cands.find? (·.2.isEmpty) | continue
    let some ci := (← getEnv).find? c | continue
    let isThm ← try Meta.isProp ci.type catch _ => pure false
    unless isThm do continue
    let ty := (← try Meta.ppExpr ci.type catch _ => pure f!"").pretty 100000
    unless (ty.splitOn "⊢").length > 1 || (ty.splitOn "-∗").length > 1 do continue
    names := names.push tk
    if (ty.splitOn "⊣⊢").length > 1 then
      rules := rules.push s!"backward mp {tk}" |>.push s!"backward mpr {tk}"
    else rules := rules.push tk
  if rules.isEmpty then return #[]
  let w := ", ".intercalate rules.toList
  return #[s!"ibubble? pureBy (first | assumption | simp_all | omega) with [{w}]"]

def closerLabel (c : String) : String :=
  if c.contains '?' then (c.takeWhile (· != '?')).toString.trimAscii.toString else c

def normName (s : String) : String :=
  String.ofList ((s.toList.filter (· != '_')).map Char.toLower)

def isWordChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '.' || c == '\'' || c.toNat > 127

/-- replace whole-word occurrences of `w` by `r`. -/
def replaceWord (s w r : String) : String := Id.run do
  let parts := s.splitOn w
  if parts.length ≤ 1 then return s
  let mut out := parts.head!
  let mut prev := parts.head!
  for p in parts.tail! do
    let okL := match prev.toList.getLast? with | some c => !isWordChar c | none => true
    let okR := match p.toList.head? with | some c => !isWordChar c | none => true
    out := out ++ (if okL && okR then r else w) ++ p
    prev := p
  return out

/-- names quoted in "Unknown identifier/constant" messages -/
def unknownNames (msg : String) : Array String := Id.run do
  let mut out := #[]
  for key in ["Unknown identifier `", "Unknown constant `", "unknown identifier '", "unknown constant '"] do
    let parts := msg.splitOn key
    for p in parts.tail! do
      let n := (p.takeWhile (fun c => c != '`' && c != '\'')).toString
      if !n.isEmpty && !out.contains n then out := out.push n
  return out

/-- name tokens: split at `.`, `_` and lower→upper case changes; lower-cased. -/
def nameTokens (s : String) : Array String := Id.run do
  let mut out : Array String := #[]
  let mut cur := ""
  let mut prevLower := false
  for c in s.toList do
    if c == '.' || c == '_' then
      if !cur.isEmpty then out := out.push cur
      cur := ""; prevLower := false
    else if c.isUpper && prevLower then
      if !cur.isEmpty then out := out.push cur
      cur := String.singleton c.toLower; prevLower := false
    else
      cur := cur.push c.toLower; prevLower := c.isLower || c.isDigit
  if !cur.isEmpty then out := out.push cur
  return out

def resolveAlias (env : Environment) (n : Name) : Name :=
  if n.getRoot == `Rocq then
    match Linter.deprecatedAttr.getParam? env n with
    | some { newName? := some t, .. } => t
    | _ => n
  else n

def nameCands (bad : String) : EngM (Array String) := do
  let cfg ← read
  let env ← getEnv
  let comps := bad.splitOn "."
  let lastRaw := comps.getLast!
  let last := normName lastRaw
  let mut out : Array String := #[]
  if let some as := cfg.aliases[bad]? then out := out ++ as
  if let some as := cfg.aliases[lastRaw]? then out := out ++ as
  let ns := (← getCurrNamespace)
  let cands := (cfg.nameIndex[last]?).getD #[]
  let pfx := (comps.dropLast.map normName)
  let score (n : Name) : Nat :=
    let s := n.toString
    let cs := (s.splitOn ".").map normName
    let miss := (pfx.filter (fun p => !cs.contains p)).length
    let exact := if (s.splitOn ".").getLast! == lastRaw then 0 else 1
    let nsBonus := if ns.isPrefixOf n || n.getPrefix.isPrefixOf ns then 0 else 1
    miss * 100 + exact * 50 + nsBonus * 10 + cs.length
  let sorted := cands.qsort (fun a b => score a < score b)
  for n in sorted do
    if out.size ≥ 5 then break
    let n := resolveAlias env n
    if env.contains n && n.toString != bad && !out.contains n.toString then
      out := out.push n.toString
  -- fuzzy: names sharing most tokens
  let toks := nameTokens bad
  if toks.size ≥ 2 then
    let mut hits : Std.HashMap Name Nat := {}
    for t in toks.toList.eraseDups do
      for n in (cfg.tokIndex[t]?).getD #[] do
        hits := hits.insert n (hits.getD n 0 + 1)
    let nt := toks.toList.eraseDups.length
    let mut scored : Array (Nat × Name) := #[]
    for (n, h) in hits.toArray do
      let m := (nameTokens n.toString).toList.eraseDups.length
      -- Jaccard * 1000
      let j := h * 1000 / (nt + m - h)
      if j ≥ 550 then scored := scored.push (j, n)
    let scored2 := scored.qsort (fun a b => a.1 > b.1 || (a.1 == b.1 && a.2.toString.length < b.2.toString.length))
    for (_, n) in scored2 do
      if out.size ≥ 9 then break
      let n := resolveAlias env n
      if env.contains n && n.toString != bad && !out.contains n.toString then
        out := out.push n.toString
  return out

def addEdit (a b : Nat) (text : String) (note : String) : EngM Unit :=
  modify fun s => { s with edits := s.edits.push ⟨a, b, text⟩, notes := s.notes.push note,
                           nrepair := s.nrepair + 1 }

def addFail (line : Nat) (src msg state : String) (lemmas : String := "") : EngM Unit :=
  modify fun s => { s with fails := s.fails.push ⟨line, src, msg, state, lemmas⟩, failed := true }

/-- Signatures of the global lemmas named in a failing step (what one would look up next). -/
def usedLemmaSigs (src : String) : EngM String := do
  let toks := (src.split (fun c => !(c.isAlphanum || c == '_' || c == '.' || c == '\'' || c.toNat > 127))).toList.map (·.toString)
  let mut out : Array String := #[]
  let mut seen : Array Name := #[]
  for tk0 in toks.eraseDups do
    if out.size ≥ 3 then break
    let tk := if tk0.endsWith ".mp" then (tk0.dropEnd 3).toString else if tk0.endsWith ".mpr" then (tk0.dropEnd 4).toString
      else if tk0.endsWith ".1" || tk0.endsWith ".2" then (tk0.dropEnd 2).toString else tk0
    if tk.length < 3 || !tk.any Char.isAlpha then continue
    let cands ← try resolveGlobalName tk.toName catch _ => pure []
    let some (c, _) := cands.find? (·.2.isEmpty) | continue
    if seen.contains c then continue
    seen := seen.push c
    let some info := (← getEnv).find? c | continue
    let isThm ← match info with
      | .thmInfo _ => pure true
      | .ctorInfo _ | .recInfo _ | .inductInfo _ => pure false
      | _ => try Meta.isProp info.type catch _ => pure false
    unless isThm do continue
    let sig ← try (do let f ← PrettyPrinter.ppSignature c; pure (f.fmt.pretty 110)) catch _ => pure ""
    if sig.isEmpty then continue
    let sig := if sig.length > 420 then (sig.take 420).toString ++ "…" else sig
    out := out.push sig
  return "\n".intercalate out.toList

/-- Try the closers on the main goal; on success record an insertion after byte `at`. -/
def tryClosers (insertAt : Nat) (col : Nat) : EngM Bool := do
  let cfg ← read
  unless cfg.repair do return false
  let gs ← Tactic.getUnsolvedGoals
  let mut closedAll := true
  let mut labels : Array String := #[]
  let mut texts : Array String := #[]
  let mut cur := gs
  while !cur.isEmpty do
    let g := cur.head!
    Tactic.setGoals [g]
    let mut done := false
    for c in cfg.closers do
      if (← get).nrepair + texts.size ≥ cfg.maxRepairs then break
      if let some c' ← runCloser c then
        texts := texts.push c'; labels := labels.push (closerLabel c); done := true; break
    if !done then
      closedAll := false
      Tactic.setGoals cur
      break
    cur := cur.tail!
  if closedAll then
    Tactic.setGoals []
    let pad := "".pushn ' ' col
    let text := "".intercalate (texts.toList.map fun t => "\n" ++ pad ++ reindent t col)
    addEdit insertAt insertAt text s!"closed remaining goal(s) with `{"; ".intercalate labels.toList}`"
    return true
  return false

/-- A step in the middle of a block cannot be run: if the closers prove every goal of the block from
here, replace the rest of the block (bytes `a..b`) by them. -/
def tryClosersReplace (a b : Nat) (col line : Nat) (src : String) : EngM Bool := do
  let cfg ← read
  unless cfg.repair do return false
  if cfg.repairDeadline != 0 && (← IO.monoMsNow) > cfg.repairDeadline then return false
  let sv ← Tactic.saveState
  let mut labels : Array String := #[]
  let mut texts : Array String := #[]
  let mut cur ← Tactic.getUnsolvedGoals
  let closers := cfg.closers ++ (← hintedClosers src)
  while !cur.isEmpty do
    let g := cur.head!
    Tactic.setGoals [g]
    let mut done := false
    for c in closers do
      if (← get).nrepair + texts.size ≥ cfg.maxRepairs then break
      if let some c' ← runCloser c then
        texts := texts.push c'; labels := labels.push (closerLabel c); done := true; break
    if !done then
      sv.restore
      return false
    cur := cur.tail!
  Tactic.setGoals []
  let pad := "".pushn ' ' col
  let text := ("\n" ++ pad).intercalate (texts.toList.map fun t => reindent t col)
  addEdit a b text s!"L{line}: `{src.takeWhile (· != '\n')}` failed; this step and the rest of its block were replaced by `{"; ".intercalate labels.toList}`"
  return true

/-- definitions of the current file occurring in the main goal -/
def localDefs : EngM (Array String) := do
  let gs ← Tactic.getUnsolvedGoals
  let some g := gs.head? | return #[]
  let env ← getEnv
  let ty ← instantiateMVars (← g.getType)
  let cs := ty.getUsedConstants
  let mut out : Array String := #[]
  for c in cs do
    if out.size ≥ 4 then break
    if (env.getModuleIdxFor? c).isNone && !c.isInternal then
      if let some (.defnInfo _) := env.find? c then
        if !(← Meta.isInstance c) then
          out := out.push c.toString
  return out

/-- definitions / projections of the main goal that the error message mentions by name -/
def namedDefs (msg : String) : EngM (Array String) := do
  let gs ← Tactic.getUnsolvedGoals
  let some g := gs.head? | return #[]
  let env ← getEnv
  let ty ← instantiateMVars (← g.getType)
  let mut out : Array String := #[]
  for c in ty.getUsedConstants do
    if out.size ≥ 3 then break
    if c.isInternal || c.isAnonymous then continue
    let nm := c.toString
    let last := match c with
      | .str _ l => l
      | _ => nm
    if last.length < 5 || (msg.splitOn last).length ≤ 1 then continue
    let isDef := match env.find? c with
      | some (.defnInfo _) => true
      | _ => false
    if isDef || env.isProjectionFn c then
      if !(← Meta.isInstance c) then out := out.push nm
  return out

/-- rewriting with a bi-entailment: turn `irewrite [r] (at H)` into applications of its directions. -/
def rewriteAlts (kw rest : String) : Array String := Id.run do
  if kw != "irewrite" && kw != "rw" && kw != "rewrite" then return #[]
  let parts := rest.splitOn "["
  if parts.length != 2 then return #[]
  let parts2 := (parts[1]!).splitOn "]"
  if parts2.length != 2 then return #[]
  let rule := (parts2[0]!).trimAscii.toString
  if rule.contains ',' || rule.isEmpty then return #[]
  let back := rule.startsWith "←" || rule.startsWith "<-"
  let r := if rule.startsWith "←" then (rule.drop 1).trimAscii.toString
           else if rule.startsWith "<-" then (rule.drop 2).trimAscii.toString else rule
  let tail := (parts2[1]!).trimAscii.toString
  let (d1, d2) := if back then ("1", "2") else ("2", "1")
  let mut out : Array String := #[]
  -- `irewrite` with an equation: plain `rw` rewrites inside the proof-mode goal
  if kw == "irewrite" && tail.isEmpty then out := out ++ #[s!"rw [{rule}]", s!"simp only [{rule}]"]
  for us in ["", " _", " _ _", " _ _ _", " _ _ _ _"] do
    if tail.isEmpty then
      out := out ++ #[s!"iapply ({r}{us}).{d1}", s!"iapply ({r}{us}).{d2}"]
    else if tail.startsWith "at " then
      let h := (tail.drop 3).trimAscii.toString
      if h.contains ' ' || h == "⊢" then return #[]
      out := out ++ #[s!"ihave {h} := ({r}{us}).{d2} $$ {h}", s!"ihave {h} := ({r}{us}).{d1} $$ {h}"]
  -- `rw` with a `⊣⊢` lemma outside the proof mode: transitivity
  if kw != "irewrite" && tail.isEmpty then
    for us in ["", " _", " _ _"] do
      let l := if back then s!"({r}{us}).symm" else s!"({r}{us})"
      out := out ++ #[s!"refine {l}.trans ?_", s!"refine {l}.1.trans ?_", s!"refine .trans ?_ {l}.2",
        s!"refine .trans ?_ {l}"]
  return out

/-- The outermost parenthesised group of `src` that contains byte position `p`. -/
def enclosingGroup (src : String) (p : Nat) : Option (Nat × Nat) := Id.run do
  let mut i : String.Pos.Raw := 0
  let mut depth := 0
  let mut start := 0
  while i.byteIdx < src.utf8ByteSize do
    let c := String.Pos.Raw.get src i
    let nx := String.Pos.Raw.next src i
    if c == '(' then
      if depth == 0 then start := i.byteIdx
      depth := depth + 1
    else if c == ')' then
      if depth > 0 then
        depth := depth - 1
        if depth == 0 && start ≤ p && p < nx.byteIdx then return some (start, nx.byteIdx)
    i := nx
  return none

/-- Replace explicit arguments of a one-line step that fail to elaborate by `(by tac)` for a standard
tactic, so that the step succeeds. Returns the new text and notes. -/
partial def fixArgs (kwLen : Nat) (cur : String) (e : StepErr) (depth : Nat) : EngM (Option (String × List String)) := do
  do
    if depth == 0 then return none
    let mut bads : Array String := #[]
    if let some p := e.pos? then
      if p.byteIdx > kwLen then
        if let some (ga, gb) := enclosingGroup cur p.byteIdx then
          let x := sub cur ga gb
          if ga > kwLen && (cur.splitOn x).length == 2 && !x.startsWith "(by " then bads := bads.push x
    for key in ["The argument\n", "ype mismatch\n"] do
      let parts := e.msg.splitOn key
      if parts.length ≥ 2 then
        let ls := (parts[1]!).splitOn "\n"
        if ls.length ≥ 2 && (ls[1]!).startsWith "has type" then
          let x := (ls[0]!).trimAscii.toString
          if x.length ≥ 2 && (cur.splitOn x).length == 2 && !bads.any (fun y => (y.splitOn x).length > 1) then
            bads := bads.push x
    for x in bads do
      let parts := cur.splitOn x
      let pre := parts[0]!
      for tac in ["assumption", "rfl", "simp", "omega", "simp_all", "grind"] do
        let rep := s!"(by {tac})"
        let cur' := pre ++ rep ++ parts[1]!
        match ← tryTextErr cur' 3000 with
        | none => return some (cur', [s!"`{x}` → `{rep}`"])
        | some e' =>
          if let some p' := e'.pos? then
            if p'.byteIdx ≥ pre.utf8ByteSize + rep.utf8ByteSize then
              if let some (fin, ns) ← fixArgs kwLen cur' e' (depth - 1) then
                return some (fin, s!"`{x}` → `{rep}`" :: ns)
    return none

def tryRepairs (t : Syntax) (err : StepErr) (isLast : Bool) : EngM Bool := do
  let cfg ← read
  unless cfg.repair do return false
  -- a speculative continuation only asks whether the rest works as written (cheap)
  if cfg.speculating then return false
  if (← get).nrepair ≥ cfg.maxRepairs then return false
  if cfg.repairDeadline != 0 && (← IO.monoMsNow) > cfg.repairDeadline then return false
  let (a, b) := stxRange t
  let col := colOf cfg a
  let src := dedent (sub cfg.script a b) col
  let line := lineOf cfg a
  let mut tph ← IO.monoMsNow
  -- 1. unknown names (iterated: a fix may uncover the next unknown name)
  let src0 := src
  let mut src := src
  let mut err := err
  let mut notes : Array String := #[]
  for _ in [0:3] do
    let bads := unknownNames err.msg
    if bads.isEmpty then break
    let mut adopted := false
    let stNow ← ppState
    for bad0 in bads do
      if adopted then break
      if !bad0.contains '.' && (bad0.length ≤ 2 || (stNow.splitOn s!"∗{bad0} :").length > 1 ||
          (stNow.splitOn s!"□{bad0} :").length > 1) then continue
      -- the message may show a namespace-resolved name; find the suffix actually written
      let mut bad := bad0
      let mut comps := bad0.splitOn "."
      while comps.length > 1 && replaceWord src bad "\x00" == src do
        comps := comps.tail!
        bad := ".".intercalate comps
      let mut firstPartial : Option (String × StepErr × String) := none
      for c in ← nameCands bad0 do
        let src' := replaceWord src bad c
        if src' != src then
          match ← tryTextErr src' with
          | none =>
            let allNotes := notes.push s!"`{bad}` → `{c}`"
            addEdit a b (reindent src' col) s!"L{line}: {", ".intercalate allNotes.toList}"
            return true
          | some e =>
            if firstPartial.isNone && !(unknownNames e.msg).contains bad0 &&
                (e.msg.splitOn "syntax error").length == 1 then
              firstPartial := some (src', e, s!"`{bad}` → `{c}`")
      if let some (src', e, note) := firstPartial then
        src := src'; err := e; notes := notes.push note; adopted := true
    if !adopted then break
  let renameNote := if notes.isEmpty then "" else ", ".intercalate notes.toList ++ "; "
  if src != src0 then
    modify fun st => { st with partial? := some (src, s!"{err.msg}\n(after auto-fix {", ".intercalate notes.toList})") }
  tph ← profMark "r1.names" tph
  -- 2. alternatives for this tactic family
  let kw := firstWord src
  let rest := (src.drop kw.length).toString
  if kw == "iintro" && !src.contains '\n' then
    -- plain names used for ∀-bound variables: make the first k of them pure patterns
    let toks := (rest.splitOn " ").filter (· != "")
    let plain (t : String) : Bool := !t.isEmpty && t.all fun c => c.isAlphanum || c == '_' || c == '\'' || c.toNat > 127 && c != '⟨' && c != '⟩' && c != '∗' && c != '□'
    let nplain := (toks.filter plain).length
    for k in List.range' 1 nplain do
      let mut cnt := 0
      let mut ts : Array String := #[]
      for t in toks do
        if plain t && cnt < k then
          ts := ts.push ("%" ++ t); cnt := cnt + 1
        else ts := ts.push t
      let src' := "iintro " ++ " ".intercalate ts.toList
      if ← tryText src' then
        addEdit a b src' s!"L{line}: `{src}` → `{src'}` (∀-bound variables need `%x`)"
        return true
  if !src.contains '\n' then
    for src' in rewriteAlts kw rest do
      if ← tryText src' then
        addEdit a b (reindent src' col) s!"L{line}: `{src}` → `{src'}`"
        return true
  for (k, tmpls) in cfg.alts do
    if k == kw then
      for tm in tmpls do
        let src' := (tm.replace "{rest}" rest).replace "{src}" src
        if src' != src then
          if ← tryText src' then
            addEdit a b (reindent src' col) s!"L{line}: `{src.takeWhile (· != '\n')}` → `{src'.takeWhile (· != '\n')}`"
            return true
  tph ← profMark "r2.alts" tph
  -- 2b. `⟨H, _⟩` on a conjunction: the dropped side is written `-`
  if (err.msg.splitOn "cannot destruct").length > 1 && !src.contains '\n' then
    let src' := (((src.replace ", _⟩" ", -⟩").replace "⟨_," "⟨-,").replace ", _," ", -,").replace ", _," ", -,"
    if src' != src && (← tryText src') then
      addEdit a b src' s!"L{line}: `{src}` → `{src'}` (a dropped component is `-`)"
      return true
  -- 2c. an ill-typed explicit proof argument: let standard automation prove the side condition
  if !src.contains '\n' && (src.splitOn " with ").length ≤ 2 && src.contains ' ' &&
      ["ype mismatch", "Function expected", "The argument", "unsolved goals", "could not synthesize",
       "failed to synthesize", "omega could not", "simp made no progress", "Unknown identifier"].any
        (fun k => (err.msg.splitOn k).length > 1) then
    -- error positions relative to the text of the step
    let e? ← if src == src0 then
        pure (some { err with pos? := err.pos?.map (fun p => ⟨p.byteIdx - a⟩), endPos? := none })
      else tryTextErr src 3000
    if let some e := e? then
      if let some (src', ns) ← fixArgs kw.length src e 2 then
        if src' != src then
          addEdit a b src' s!"L{line}: {renameNote}{", ".intercalate ns}"
          return true
  tph ← profMark "r2c.args" tph
  -- 3. preparation steps
  let unfolds ← localDefs
  -- a definition whose proof fields are `sorry`: its equation lemmas would make the proof "use sorry";
  -- unfold it by `delta` instead
  let env ← getEnv
  let usesSorry (c : Name) : Bool := Id.run do
    let some ci := env.find? c | return false
    let some v := ci.value? | return false
    for u in v.getUsedConstants do
      if u == ``sorryAx then return true
      if u.isInternal || (u.toString.splitOn "._proof_").length > 1 then
        if let some ui := env.find? u then
          if let some uv := ui.value? (allowOpaque := true) then
            if uv.getUsedConstants.contains ``sorryAx then return true
    return false
  let mut preps := cfg.preps
  -- a premise that is still under a modality: eliminate the modality first
  if (err.msg.splitOn "IntoWand").length > 1 && !src.contains '\n' then
    let parts := src.splitOn "$$"
    if parts.length == 2 then
      let spec := ((parts[1]!).splitOn " with ")[0]!
      let ids := (spec.split (fun c => !(c.isAlphanum || c == '_' || c == '\'' || c == '%' || c == '#' || c.toNat > 127))).toList.map (·.toString)
      for h in ids do
        if !h.isEmpty && !h.startsWith "%" && !h.startsWith "#" && (h.get 0).isAlpha then
          preps := preps.push s!"imod {h}"
  if !unfolds.isEmpty then
    preps := #["unfold " ++ " ".intercalate unfolds.toList] ++ (unfolds.map ("unfold " ++ ·)) ++ preps
  let named ← namedDefs err.msg
  let mut namedPreps : Array String := #[]
  for c in named do
    let cands ← try resolveGlobalName c.toName catch _ => pure []
    let bad := match cands.find? (·.2.isEmpty) with
      | some (n, _) => usesSorry n
      | none => false
    -- (`unfold`/`delta` of such a definition would put its `sorry` into the proof term)
    if bad then namedPreps := namedPreps.push s!"simp only [{c}]"
    else namedPreps := namedPreps.push s!"simp only [{c}]" |>.push s!"unfold {c}"
  preps := namedPreps ++ preps
  let st0 ← ppState
  for p in preps.toList.eraseDups do
    -- run the preparation alone first: when it fails or changes nothing, the step need not be retried
    let sv ← Tactic.saveState
    unless ← tryText p 4000 do continue
    if (← ppState) == st0 then
      sv.restore (restoreInfo := false)
      continue
    let okStep ← tryText src
    sv.restore (restoreInfo := false)
    if okStep then
      let src' := p ++ "\n" ++ src
      if ← tryText src' then
        addEdit a b (reindent src' col) s!"L{line}: {renameNote}inserted `{p}`"
        return true
  tph ← profMark "r3.preps" tph
  -- 3b. a name that resolves to a core/Std constant although Iris has a lemma of the same name
  --     (`and_comm`, `or_comm`, `and_elim_l`… used as a BI lemma)
  if !src.contains '\n' then
    let toks := (src.split (fun c => !(c.isAlphanum || c == '_' || c == '.' || c == '\'' || c.toNat > 127))).toList.map (·.toString)
    for tk0 in toks.eraseDups do
      let tk := if tk0.endsWith ".mp" then (tk0.dropEnd 3).toString else if tk0.endsWith ".mpr" then (tk0.dropEnd 4).toString
        else if tk0.endsWith ".1" || tk0.endsWith ".2" then (tk0.dropEnd 2).toString else tk0
      if tk.length < 3 || !tk.any Char.isAlpha then continue
      let cands ← try resolveGlobalName tk.toName catch _ => pure []
      let isIris (n : Name) : Bool := (`Iris).isPrefixOf n || (`IrisITree).isPrefixOf n
      -- (an ambiguous name is elaborated as an overload; force the Iris reading)
      let some (c, _) := cands.find? (fun x => x.2.isEmpty && !isIris x.1) | continue
      let lastRaw := (tk.splitOn ".").getLast!
      let homs := ((cands.filter (fun x => x.2.isEmpty && isIris x.1)).map (·.1)).toArray ++
        (((cfg.nameIndex[normName lastRaw]?).getD #[]).filter fun n =>
          isIris n && (n.toString.splitOn ".").getLast! == lastRaw)
      for n in homs.toList.take 3 do
        let src' := replaceWord src tk0 (n.toString ++ (tk0.drop tk.length).toString)
        if src' != src && (← tryText src') then
          addEdit a b (reindent src' col) s!"L{line}: `{tk}` → `{n}` (the Iris lemma, not `{c}`)"
          return true
  tph ← profMark "r3b.homonyms" tph
  -- 4. a failing last step: replace by a closer
  if isLast then
    let gs ← Tactic.getUnsolvedGoals
    if let g :: rest := gs then
      for c in cfg.closers ++ (← hintedClosers src) do
        let sv ← Tactic.saveState
        Tactic.setGoals [g]
        if let some c' ← runCloser c then
          Tactic.setGoals rest
          addEdit a b (reindent c' col) s!"L{line}: `{src.takeWhile (· != '\n')}` → `{closerLabel c}`"
          return true
        sv.restore
  let _ ← profMark "r4.lastCloser" tph
  return false

/-- For a step `have h : T := proof` (also `obtain pat : T := proof`, `replace`, `haveI`): the text up to and
including the `:=` that separates statement and proof. `none` when the step states no type. -/
def typedHaveHead (src : String) : Option String := Id.run do
  let kw := firstWord src
  unless ["have", "obtain", "replace", "haveI"].contains kw do return none
  let cs := src.toList.toArray
  let mut depth : Nat := 0
  let mut colon := false
  let mut i := 0
  while i < cs.size do
    let c := cs[i]!
    if c == '(' || c == '[' || c == '{' || c == '⟨' then depth := depth + 1
    else if c == ')' || c == ']' || c == '}' || c == '⟩' then depth := depth - 1
    else if depth == 0 && c == ':' then
      if i + 1 < cs.size && cs[i+1]! == '=' then
        return if colon then some (String.ofList (cs.extract 0 (i + 2)).toList) else none
      colon := true
    i := i + 1
  return none

mutual
partial def runSeq (seq : Syntax) (finish : EngM Bool := pure true) : EngM Bool :=
  runFrom (seqItems seq) 0 finish

/-- Run `items[i:]`, then `finish`. A step `first | a | b` is a backtracking choice point: the
alternative is kept only if the rest of the sequence (and `finish`) succeeds with it. -/
partial def runFrom (items : Array Syntax) (i : Nat) (finish : EngM Bool) : EngM Bool := do
  let cfg ← read
  if h : i < items.size then
    let t := items[i]
    let gs ← Tactic.getUnsolvedGoals
    if gs.isEmpty then
      if cfg.repair && i > 0 then
        let (_, pe) := stxRange items[i-1]!
        let (_, le) := stxRange items.back!
        addEdit pe le "" s!"dropped L{lineOf cfg (stxRange t).1}.. (no goals left)"
        return true
      else
        let (a, b) := stxRange t
        addFail (lineOf cfg a) (sub cfg.script a b) "no goals left to prove here" "no goals"
        return false
    let alts := if t.getKind == ``Lean.Parser.Tactic.first then t[1].getArgs.map (·[1]) else #[]
    if cfg.repair && alts.size > 1 then
      let saved ← Tactic.saveState
      let rs0 ← get
      let nf := rs0.fails.size
      let mut best : Option (Nat × RunState × Tactic.SavedState) := none
      let mut altErrs : Array (Nat × String) := #[]
      for alt in alts do
        saved.restore (restoreInfo := false)
        set rs0
        let ok1 ← runSeq alt
        let ok ← if ok1 && (← get).fails.size == nf then runFrom items (i + 1) finish else pure false
        let rs ← get
        if ok && rs.fails.size == nf then
          -- keep this alternative: delete the rest of the `first` syntax and fix the indentation
          let (ta, tb) := stxRange t
          let (aa, ab) := stxRange alt
          let d := colOf cfg aa - colOf cfg ta
          let mut eds : Array Edit := #[⟨ta, aa, ""⟩, ⟨ab, tb, ""⟩]
          let bytes := cfg.script.toUTF8
          for p in [aa:ab] do
            if bytes[p]! == 10 then
              let mut n := 0
              while n < d && p + 1 + n < ab && bytes[p + 1 + n]! == 32 do n := n + 1
              if n > 0 then eds := eds.push ⟨p + 1, p + 1 + n, ""⟩
          -- edits made inside the alternative: their continuation lines move left as well
          let fixText (txt : String) : String :=
            "\n".intercalate ((txt.splitOn "\n").mapIdx fun i l =>
              if i == 0 then l else
                let n := (l.takeWhile (· == ' ')).length
                (l.drop (min n d)).toString)
          modify fun st => { st with
            edits := (st.edits.map fun e =>
              if e.start ≥ aa && e.stop ≤ ab then { e with text := fixText e.text } else e) ++ eds }
          return true
        let score := if rs.fails.size > nf then (rs.fails.back!).line else 1000000
        let tEnd := lineOf cfg (stxRange t).2
        if h : nf < rs.fails.size then
          let f := rs.fails[nf]
          let m1 := ((f.msg.splitOn "\n").headD "").take 160
          -- only failures of the alternative itself are worth reporting (not those of later steps)
          altErrs := altErrs.push (score, if f.line ≤ tEnd then s!"`{f.src.take 70}`: {m1}" else "")
        else
          altErrs := altErrs.push (score, "")
        let better := match best with
          | none => true
          | some (sc, _, _) => score > sc
        if better then best := some (score, rs, ← Tactic.saveState)
      if let some (sc, rs, ts) := best then
        ts.restore (restoreInfo := false)
        -- the report shows the alternative that got furthest; mention why the others failed
        let bestIdx := (altErrs.findIdx? fun (s', _) => s' == sc).getD 0
        let others := ((altErrs.mapIdx fun i (_, m) => if i == bestIdx then "" else m).filter (!·.isEmpty))
        let tEnd := lineOf cfg (stxRange t).2
        let rs := if h : nf < rs.fails.size then
            if others.isEmpty || rs.fails[nf].line > tEnd then rs else
              let f := rs.fails[nf]
              let msg' := f.msg ++ "\nother alternatives of this `first`: " ++ "; ".intercalate others.toList
              let f' : Failure := { f with msg := msg' }
              let fails' := rs.fails.set nf f'
              { rs with fails := fails' }
          else rs
        set rs
      return false
    let rsPre ← get
    let ok ← runStep t (i + 1 == items.size)
    if !ok then
      if cfg.repair && i + 1 < items.size && !cfg.speculating then
        let rsFail ← get
        let tsFail ← Tactic.saveState
        let (a, _) := stxRange t
        let (_, le) := stxRange items.back!
        set rsPre
        if ← timed "closersReplace" (tryClosersReplace a le (colOf cfg a) (lineOf cfg a) (sub cfg.script a le)) then
          return (← finish)
        tsFail.restore (restoreInfo := false)
        set rsFail
        let (_, b) := stxRange t
        let live := cfg.repairDeadline == 0 || (← IO.monoMsNow) ≤ cfg.repairDeadline
        -- recovery 1: the step is not needed (the rest of the script works without it): drop it
        if cfg.skipRepair && !cfg.speculating && live && rsFail.fails.size == rsPre.fails.size + 1 then
          set rsPre
          let ok2 ← withReader (fun c => { c with speculating := true }) (timed "skipRepair" (runFrom items (i + 1) finish))
          let rs2 ← get
          if ok2 && rs2.failed == rsPre.failed && rs2.fails.size == rsPre.fails.size then
            let (na, _) := stxRange items[i+1]!
            addEdit a na "" s!"dropped L{lineOf cfg a} `{((sub cfg.script a b).takeWhile (· != '\n')).toString.take 60}` (it fails here and the rest works without it)"
            return true
          tsFail.restore (restoreInfo := false)
          set rsFail
        -- recovery 2: a `have h : T := proof` whose proof fails: report it, assume `h`, and keep checking,
        -- so that one round also shows what goes wrong after it
        if cfg.assumeHave && !cfg.speculating && live && rsFail.fails.size ≤ rsPre.fails.size + 1
            && rsFail.fails.size < 3 then
          if let some hd := typedHaveHead (dedent (sub cfg.script a b) (colOf cfg a)) then
            if ← tryText (hd ++ " sorry") then
              modify fun st => { st with fails := st.fails.modify (st.fails.size - 1) fun f =>
                { f with msg := f.msg ++ "\n(checking continued below with this `have` assumed)" } }
              let _ ← runFrom items (i + 1) finish
              return false
            tsFail.restore (restoreInfo := false)
            set rsFail
      return false
    runFrom items (i + 1) finish
  else finish

partial def runStep (t : Syntax) (isLast : Bool) : EngM Bool := do
  let cfg ← read
  let (a, b) := stxRange t
  if t.getKind == ``cdot then
    let gs ← Tactic.getUnsolvedGoals
    Tactic.setGoals [gs.head!]
    let inner := (findKind? ``Parser.Tactic.tacticSeq t).getD t[1]
    let items := seqItems inner
    let (la, le) := stxRange items.back!
    let fin : EngM Bool := do
      if (← Tactic.getUnsolvedGoals).isEmpty then return true
      if ← timed "closersBlock" (tryClosers le (colOf cfg (stxRange items[0]!).1)) then return true
      addFail (lineOf cfg la) "(end of this `·` block)" "unsolved goals at the end of this block" (← ppState)
      return false
    let _ ← runSeq inner fin
    for g in (← Tactic.getUnsolvedGoals) do
      try g.admit catch _ => pure ()
    Tactic.setGoals gs.tail!
    return true
  else if (firstWord (sub cfg.script a b)).takeWhile (· != '?') == "ibubble" then
    -- an explicit call of the search tactic: replace it by the proof script it finds
    let src := sub cfg.script a b
    let gs ← Tactic.getUnsolvedGoals
    let src' := if (src.splitOn "ibubble?").length > 1 then src else "ibubble?" ++ (src.drop 7).toString
    Tactic.setGoals [gs.head!]
    let r ← withReader (fun c => { c with searchHb := 3 * c.searchHb }) (runCloser src')
    match r with
    | some txt =>
      Tactic.setGoals gs.tail!
      addEdit a b (reindent txt (colOf cfg a)) s!"L{lineOf cfg a}: `ibubble` replaced by the proof it found"
      return true
    | none =>
      Tactic.setGoals gs
      addFail (lineOf cfg a) (src.takeWhile (· != '\n')).toString "ibubble: no proof found within the search budget (it uses the hypotheses and the lemmas given by `with [..]`)" (← ppState)
      return false
  else
    let kw0 := firstWord (sub cfg.script a b)
    let tn0 ← IO.monoNanosNow
    let r0 ← timed "step" (tryTac t)
    let tn1 ← IO.monoNanosNow
    profRef.modify fun arr => Id.run do
      let mut arr := arr
      for (k, v) in [("us:" ++ kw0, (tn1 - tn0) / 1000), ("n:" ++ kw0, 1)] do
        arr := match arr.findIdx? (·.1 == k) with
          | some i => arr.modify i fun (k, w) => (k, w + v)
          | none => arr.push (k, v)
      return arr
    match r0 with
    | none => return true
    | some err =>
      -- locate the failure inside a multi-line step now: the repair attempts overwrite the info trees
      let mut loc1 : Option (String × Nat) := none
      if let some p := err.pos? then
        if p.byteIdx > a && p.byteIdx ≤ b then
          if let some (st, _) ← innerState? p then loc1 := some (st, p.byteIdx)
      let loc2 ← if lineOf cfg b > lineOf cfg a then lastStarted? a b else pure none
      modify fun st => { st with partial? := none }
      if ← timed "repairs" (tryRepairs t err isLast) then return true
      if let some (src', msg') := (← get).partial? then
        let col := colOf cfg a
        let ed : Edit := ⟨a, b, reindent src' col⟩
        modify fun st => { st with partial? := none, edits := st.edits.push ed }
        addFail (lineOf cfg a) (src'.takeWhile (· != '\n')).toString msg' (← ppState)
        return false
      let stOuter ← ppState
      let mut line := lineOf cfg a
      let mut state := stOuter
      let mut src := (sub cfg.script a b)
      let mut located := false
      if let some (st, sp) := loc1 then
        state := st
        line := lineOf cfg sp
        src := ((cfg.script.splitOn "\n").getD (line - 1) "").trimAscii.toString
        located := line != lineOf cfg a
      if !located then
        -- a multi-line step (`have … := by`, `cases … with`, `case … =>`): report the inner step it stopped at
        if let some (st, sp) := loc2 then
          if lineOf cfg sp > lineOf cfg a then
            state := st
            line := lineOf cfg sp
            src := ((cfg.script.splitOn "\n").getD (line - 1) "").trimAscii.toString
      src := (src.takeWhile (· != '\n')).toString
      let lem ← try usedLemmaSigs src catch _ => pure ""
      addFail line src err.msg state lem
      return false
end

end IpX

open IpX

structure CandOut where
  json : Json

def applyEdits (script : String) (edits : Array IpX.Edit) : String := Id.run do
  let es := edits.qsort (fun x y => x.start < y.start || (x.start == y.start && x.stop < y.stop))
  let mut out := ""
  let mut pos := 0
  for e in es do
    if e.start < pos then continue
    out := out ++ sub script pos e.start ++ e.text
    pos := e.stop
  out := out ++ sub script pos script.utf8ByteSize
  return out

/-- Normal elaboration of a text continuation from a command state; returns (ok, msgs, ms). -/
def elabCheck (file pfx cand : String) (st0 : Command.State) : IO (Bool × Array Json × Nat) := do
  let t0 ← IO.monoMsNow
  let input := pfx ++ cand
  let inputCtx := Parser.mkInputContext input file
  let startPos : String.Pos.Raw := ⟨pfx.utf8ByteSize⟩
  let mut pstate : Parser.ModuleParserState := { pos := startPos, recovering := false }
  let mut cst := { st0 with messages := {} }
  let mut ok := true
  let mut out : Array Json := #[]
  let mut done := false
  let line0 := (inputCtx.fileMap.toPosition startPos).line
  while !done do
    let scope := cst.scopes.head!
    let pmctx : Parser.ParserModuleContext :=
      { env := cst.env, options := scope.opts, currNamespace := scope.currNamespace,
        openDecls := scope.openDecls }
    let (cmd, ps, pmsgs) := Parser.parseCommand inputCtx pmctx pstate {}
    pstate := ps
    let cmdCtx : Command.Context :=
      { cmdPos := pstate.pos, fileName := file, fileMap := inputCtx.fileMap, snap? := none,
        cancelTk? := none }
    let r ← EIO.toIO' <| (Command.elabCommandTopLevel cmd cmdCtx).run cst
    let mut msgs := pmsgs
    match r with
    | .ok (_, c) =>
      -- messages reported through snapshot tasks (e.g. the `sorry` warning of an equation lemma that the
      -- proof makes Lean generate) are part of what a file build reports
      let mut extra : MessageLog := {}
      for t in c.snapshotTasks do
        for sn in t.get.getAll do
          extra := extra ++ sn.diagnostics.msgLog
      cst := { c with snapshotTasks := #[] }; msgs := msgs ++ c.messages ++ extra
    | .error e =>
      ok := false
      let txt ← e.toMessageData.toString
      out := out.push (Json.mkObj [("sev", "error"), ("line", 0), ("text", s!"internal: {txt}")])
    for m in msgs.toList do
      let text ← m.data.toString
      if m.severity == .error then ok := false
      if m.severity == .warning && (text.splitOn "sorry").length > 1 then
        out := out.push (Json.mkObj [("sev", "sorry"), ("line", (m.pos.line - line0 + 1 : Nat)), ("text", text)])
      else if m.severity == .error then
        out := out.push (Json.mkObj [("sev", "error"), ("line", (m.pos.line - line0 + 1 : Nat)), ("col", m.pos.column), ("text", text)])
    done := Parser.isTerminalCommand cmd
  let t1 ← IO.monoMsNow
  return (ok, out, t1 - t0)

structure HoleInfo where
  ctx : ContextInfo
  goal : MVarId
  mctx : MetavarContext

partial def findSorryHoles (t : InfoTree) (ctx? : Option ContextInfo)
    (acc : Array (String.Pos.Raw × HoleInfo)) : Array (String.Pos.Raw × HoleInfo) :=
  match t with
  | .context pc t => findSorryHoles t (pc.mergeIntoOuter? ctx?) acc
  | .node i cs =>
    let acc := match i, ctx? with
      | .ofTacticInfo ti, some ctx =>
        if ti.stx.getKind == ``Parser.Tactic.tacticSorry then
          match ti.stx.getPos? (canonicalOnly := true), ti.goalsBefore with
          | some p, g :: _ => acc.push (p, { ctx, goal := g, mctx := ti.mctxBefore })
          | _, _ => acc
        else acc
      | _, _ => acc
    cs.foldl (fun acc c => findSorryHoles c ctx? acc) acc
  | .hole _ => acc

structure ReqCfg where
  allowSorry : Bool := false
  envPre : Environment
  closers : Array String
  preps : Array String
  alts : Array (String × Array String)
  aliases : Std.HashMap String (Array String)
  nameIndex : Std.HashMap String (Array Name)
  tokIndex : Std.HashMap String (Array Name)
  maxRepairs : Nat
  repair : Bool
  searchHb : Nat := 4000
  /-- only elaborate the declaration with the scripts filled in (no stepwise run, nothing else touches the
  environment first — e.g. no equation lemma is realized before the check) -/
  checkOnly : Bool := false

/-- Run a parsed script on a hole. Returns (success, repairedScript, notes, fails, openState). -/
def runParsed (h : HoleInfo) (script : String) (seq : Syntax) (pmctx : Parser.ParserModuleContext)
    (rc : ReqCfg) (declName : Name) :
    IO (Bool × String × Array String × Array IpX.Failure × String) := do
  let ctx := { h.ctx with mctx := h.mctx }
  let now ← IO.monoMsNow
  -- (dropping a failing step when the rest works without it costs more time than it saves: opt-in)
  let noSkip := (← IO.getEnv "IPX_SKIP").isNone
  let noAssume := (← IO.getEnv "IPX_NO_ASSUME").isSome
  let cfg : IpX.Cfg := {
    skipRepair := !noSkip, assumeHave := !noAssume,
    script := script, fileMap := FileMap.ofString script, pmctx := pmctx, closers := rc.closers,
    preps := rc.preps, alts := rc.alts, aliases := rc.aliases, nameIndex := rc.nameIndex,
    tokIndex := rc.tokIndex,
    maxRepairs := rc.maxRepairs, repair := rc.repair, searchHb := rc.searchHb,
    repairDeadline := now + 20000 }
  let act : MetaM (Bool × RunState × String) := h.goal.withContext do
    let tac : Tactic.TacticM (Bool × RunState × String) := do
      let ((ok, openSt), rs) ← (do
          let items := seqItems seq
          let (_, le) := stxRange items.back!
          let fin : EngM Bool := do
            if (← Tactic.getUnsolvedGoals).isEmpty then return true
            timed "closersEnd" (tryClosers le (colOf cfg (stxRange items[0]!).1))
          let ok ← IpX.runSeq seq fin
          let rem ← Tactic.getUnsolvedGoals
          let mut openSt := ""
          if !rem.isEmpty && !(← get).failed then
            openSt ← ppState
          return (ok, openSt) : EngM (Bool × String)).run cfg |>.run {}
      let rem ← Tactic.getUnsolvedGoals
      return (ok && rem.isEmpty && !rs.failed, rs, openSt)
    let termAct : TermElabM (Bool × RunState × String) := do
      let (r, _) ← (tac.run { elaborator := .anonymous }).run { goals := [h.goal] }
      Term.synthesizeSyntheticMVarsNoPostponing
      let e ← instantiateMVars (mkMVar h.goal)
      let good := r.1 && (rc.allowSorry || !e.hasSorry) && !e.hasExprMVar
      let mut rs := r.2.1
      if r.1 && !good && rs.fails.isEmpty then
        let why := if e.hasSorry then
            "the script closes the goal but its proof term contains `sorry`: a step (`unfold f`, `delta f`, `simp [f]`, `rw [f]`) unfolds a definition whose own proof fields are still `sorry`. State the unfolded goal with `change …`/`show …` instead, or apply the lemma directly (it unifies up to unfolding)."
          else "the script closes the goal but leaves metavariables (an argument `_`/`?_` was never determined): give it explicitly"
        rs := { rs with fails := rs.fails.push ⟨0, "(whole script)", why, "", ""⟩ }
      return (good, rs, r.2.2)
    termAct.run' { declName? := some declName }
  try
    let (good, rs, openSt) ← ctx.runMetaM {} act
    pure (good, applyEdits script rs.edits, rs.notes, rs.fails, openSt)
  catch e =>
    pure (false, script, #[], #[⟨0, "", s!"engine error: {e}", "", ""⟩], "")

/-- Run one script on one hole. Returns (success, repairedScript, notes, fails, openState). -/
def runHole (h0 : HoleInfo) (script : String) (rc : ReqCfg) (declName : Name) :
    IO (Bool × String × Array String × Array IpX.Failure × String) := do
  -- Prefer the environment from before the declaration (so that the theorem cannot refer to
  -- itself); fall back to the elaboration-time one if the goal mentions auxiliary constants.
  let usesAux ← ({ h0.ctx with mctx := h0.mctx }).runMetaM {} <| h0.goal.withContext do
    let mut es : Array Expr := #[← instantiateMVars (← h0.goal.getType)]
    for d in (← getLCtx) do
      es := es.push (← instantiateMVars d.type)
    return es.any fun e => (e.find? fun
      | .const n _ => !rc.envPre.contains n
      | _ => false).isSome
  let h : HoleInfo := if usesAux then h0 else { h0 with ctx := { h0.ctx with env := rc.envPre } }
  let ctx := { h.ctx with mctx := h.mctx }
  let pmctx : Parser.ParserModuleContext :=
    { env := ctx.env, options := ctx.options, currNamespace := ctx.currNamespace,
      openDecls := ctx.openDecls }
  if script.trimAscii.isEmpty then
    let st ← ctx.runMetaM {} (do return (← Meta.ppGoal h.goal).pretty 110)
    return (false, script, #[], #[], st)
  match parseSeq pmctx script with
  | .ok seq => runParsed h script seq pmctx rc declName
  | .error e =>
    -- message looks like "<script>:L:C: msg"
    let parts := e.splitOn ":"
    let line := (parts.getD 1 "0").toNat!
    let msg := ":".intercalate (parts.drop 3)
    let lines := script.splitOn "\n"
    let src := (lines.getD (line - 1) "").trimAscii.toString
    -- run the longest parsable prefix to show the state in front of the syntax error
    let mut state := ""
    let mut k := line - 1
    let mut tries := 0
    let mut pre : Array IpX.Failure := #[]
    while k > 0 && tries < 4 do
      let p := "\n".intercalate (lines.take k)
      match parseSeq pmctx p with
      | .ok seq =>
        let (_, _, _, fs, openSt) ← runParsed h p seq pmctx { rc with repair := false } declName
        pre := fs
        state := if openSt.isEmpty then "" else openSt
        break
      | .error _ => k := k - 1; tries := tries + 1
    if !pre.isEmpty then
      return (false, script, #[], pre.push ⟨line, src, "syntax error:" ++ msg, "", ""⟩, "")
    return (false, script, #[], #[⟨line, src, "syntax error:" ++ msg, state, ""⟩], "")

def fillDecl (decl : String) (holes : Array (Array Nat)) (scripts : Array String) : String := Id.run do
  let mut out := ""
  let mut pos := 0
  let mut i := 0
  for h in holes do
    let a := h[0]!
    let b := h[1]!
    let before := sub decl 0 a
    let lastLine := (before.splitOn "\n").getLast!
    let ind := (lastLine.takeWhile (· == ' ')).length + 2
    let pad := "".pushn ' ' ind
    let script := scripts.getD i (scripts.back?.getD "")
    let body := "\n".intercalate ((script.splitOn "\n").map fun l => if l.trimAscii.isEmpty then l else pad ++ l)
    out := out ++ sub decl pos a ++ "by\n" ++ body
    pos := b
    i := i + 1
  return out ++ sub decl pos decl.utf8ByteSize

unsafe def main (args : List String) : IO UInt32 := do
  let [reqFile] := args | do IO.eprintln "usage: ipx request.json"; return 1
  let req ← IO.ofExcept (Json.parse (← IO.FS.readFile reqFile))
  let file ← IO.ofExcept (req.getObjValAs? String "file")
  let modStr ← IO.ofExcept (req.getObjValAs? String "module")
  let pfx ← IO.ofExcept (req.getObjValAs? String "prefix")
  let decl ← IO.ofExcept (req.getObjValAs? String "decl")
  let holes ← IO.ofExcept (req.getObjValAs? (Array (Array Nat)) "holes")
  let cands ← IO.ofExcept (req.getObjValAs? (Array (Array String)) "candidates")
  let closers := (req.getObjValAs? (Array String) "closers").toOption.getD #[]
  let preps := (req.getObjValAs? (Array String) "preps").toOption.getD #[]
  let maxRepairs := (req.getObjValAs? Nat "maxRepairs").toOption.getD 8
  let repair := (req.getObjValAs? Bool "repair").toOption.getD true
  let mut alts : Array (String × Array String) := #[]
  if let .ok (.obj kvs) := req.getObjVal? "alts" then
    for (k, v) in kvs.toArray do
      if let .ok (arr : Array String) := fromJson? v then alts := alts.push (k, arr)
  let mut aliases : Std.HashMap String (Array String) := {}
  if let .ok (.obj kvs) := req.getObjVal? "aliases" then
    for (k, v) in kvs.toArray do
      if let .ok (arr : Array String) := fromJson? v then aliases := aliases.insert k arr
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let inputCtx := Parser.mkInputContext pfx file
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let header : HeaderSyntax := header
  let mut opts : Options := {}
  opts := opts.setBool `Elab.async false
  let (env, messages) ← processHeaderCore header.startPos header.imports header.isModule opts
    messages inputCtx (mainModule := modStr.toName) (headerStx? := header)
  let mut hdrErrs : Array String := #[]
  for m in messages.toList do
    if m.severity == .error then hdrErrs := hdrErrs.push (← m.data.toString)
  -- prefix
  let mut pstate := parserState
  let mut cst := Command.mkState env {} opts
  let mut prefixErrs : Array Json := #[]
  let tp0 ← IO.monoMsNow
  repeat
    let scope := cst.scopes.head!
    let pmctx : Parser.ParserModuleContext :=
      { env := cst.env, options := scope.opts, currNamespace := scope.currNamespace,
        openDecls := scope.openDecls }
    let (cmd, ps, pmsgs) := Parser.parseCommand inputCtx pmctx pstate {}
    if Parser.isTerminalCommand cmd then break
    pstate := ps
    let cmdCtx : Command.Context :=
      { cmdPos := pstate.pos, fileName := file, fileMap := inputCtx.fileMap, snap? := none,
        cancelTk? := none }
    let r ← EIO.toIO' <| (Command.elabCommandTopLevel cmd cmdCtx).run cst
    match r with
    | .ok (_, c) =>
      cst := c
      for m in (pmsgs ++ c.messages).toList do
        if m.severity == .error then
          let txt ← m.data.toString
          prefixErrs := prefixErrs.push (Json.mkObj [("line", m.pos.line), ("text", txt)])
    | .error e =>
      let txt ← e.toMessageData.toString
      prefixErrs := prefixErrs.push (Json.mkObj [("line", 0), ("text", s!"internal: {txt}")])
  let tp1 ← IO.monoMsNow
  -- elaborate the declaration with sorries to capture the hole goals
  let inputD := pfx ++ decl
  let inputCtxD := Parser.mkInputContext inputD file
  let mut pstateD : Parser.ModuleParserState := { pos := ⟨pfx.utf8ByteSize⟩, recovering := false }
  let mut cstD := { cst with infoState := { enabled := true }, messages := {} }
  let mut holeInfos : Array (String.Pos.Raw × HoleInfo) := #[]
  let mut declErrs : Array String := #[]
  let mut declName : Name := .anonymous
  repeat
    let scope := cstD.scopes.head!
    let pmctx : Parser.ParserModuleContext :=
      { env := cstD.env, options := scope.opts, currNamespace := scope.currNamespace,
        openDecls := scope.openDecls }
    let (cmd, ps, _) := Parser.parseCommand inputCtxD pmctx pstateD {}
    if Parser.isTerminalCommand cmd then break
    pstateD := ps
    if let some id := findKind? ``Parser.Command.declId cmd then
      declName := scope.currNamespace ++ id[0].getId
    let cmdCtx : Command.Context :=
      { cmdPos := pstateD.pos, fileName := file, fileMap := inputCtxD.fileMap, snap? := none,
        cancelTk? := none }
    let r ← EIO.toIO' <| (Command.elabCommandTopLevel cmd cmdCtx).run cstD
    match r with
    | .ok (_, c) =>
      cstD := c
      for m in c.messages.toList do
        if m.severity == .error then declErrs := declErrs.push (← m.data.toString)
      holeInfos := c.infoState.trees.foldl (fun acc t => findSorryHoles t none acc) holeInfos
    | .error e =>
      let txt ← e.toMessageData.toString
      declErrs := declErrs.push s!"internal: {txt}"
  -- match holes by position (`by sorry`: the sorry tactic starts 3 bytes after the hole start)
  let base := pfx.utf8ByteSize
  let mut hinfos : Array (Option HoleInfo) := #[]
  for h in holes do
    let a := base + h[0]!
    let b := base + h[1]!
    hinfos := hinfos.push ((holeInfos.find? fun (p, _) => a ≤ p.byteIdx && p.byteIdx < b).map (·.2))
  -- name indexes for repairs (built in the background; only repairs need them)
  let envI := cst.env
  let idxTask : Task (Std.HashMap String (Array Name) × Std.HashMap String (Array Name)) :=
    Task.spawn (prio := .dedicated) fun _ =>
      if !repair then ({}, {}) else
      let modNames := envI.header.moduleNames
      let ours (n : Name) : Bool :=
        match envI.getModuleIdxFor? n with
        | some i => (modNames[i.toNat]!).getRoot.toString.startsWith "Iris"
        | none => true
      envI.constants.fold (init := ({}, {})) fun (m, t) n _ =>
        if n.isInternal || n.hasMacroScopes then (m, t) else
        match n with
        | .str _ s =>
          let k := normName s
          let m := m.insert k ((m.getD k #[]).push n)
          let t := if ours n then
              (nameTokens n.toString).toList.eraseDups.foldl (fun t tk => t.insert tk ((t.getD tk #[]).push n)) t
            else t
          (m, t)
        | _ => (m, t)
  let allowSorry := (req.getObjValAs? Bool "allowSorry").toOption.getD false
  let searchHb := (req.getObjValAs? Nat "searchHb").toOption.getD 4000
  let rcBase : ReqCfg := { allowSorry, envPre := cst.env, closers, preps, alts, aliases, nameIndex := {}, tokIndex := {}, maxRepairs, repair, searchHb }
  let getRc (rc : ReqCfg) : ReqCfg :=
    if rc.repair then { rc with nameIndex := idxTask.get.1, tokIndex := idxTask.get.2 } else rc
  let rc0 := rcBase
  -- run candidates in parallel
  let process (cands : Array (Array String)) (rc : ReqCfg) : IO (Array Json) := do
    let rc := getRc rc
    let mkTask (scripts : Array String) : IO (Task (Except IO.Error Json)) := IO.asTask (prio := .dedicated) do
      let t0 ← IO.monoMsNow
      IpX.profRef.set #[]
      let mut finals : Array String := #[]
      let mut notes : Array String := #[]
      let mut fails : Array Json := #[]
      let mut opens : Array String := #[]
      let mut good := true
      let mut hi := 0
      for hole? in hinfos do
        let script := scripts.getD hi (scripts.back?.getD "")
        match hole? with
        | none =>
          good := false
          fails := fails.push (Json.mkObj [("line", 0), ("src", ""), ("msg", "could not locate the proof hole"), ("state", ""), ("hole", hi)])
          finals := finals.push script
        | some h =>
          if rc.checkOnly then
            finals := finals.push script
            hi := hi + 1
            continue
          let (ok, fin, ns, fs, openSt) ← runHole h script rc declName
          finals := finals.push fin
          notes := notes ++ ns
          if !ok then good := false
          for f in fs do
            fails := fails.push (Json.mkObj [("line", f.line), ("src", f.src), ("msg", f.msg), ("state", f.state), ("lemmas", f.lemmas), ("hole", hi)])
          if !openSt.isEmpty then opens := opens.push openSt
        hi := hi + 1
      let t1 ← IO.monoMsNow
      let mut ok := false
      let mut ms := 0
      let mut checkMsgs : Array Json := #[]
      if good then
        let (ok', msgs, ms') ← elabCheck file pfx (fillDecl decl holes finals) cst
        let hasSorry := msgs.any fun m => (m.getObjValAs? String "sev").toOption == some "sorry"
        ok := ok' && (allowSorry || !hasSorry); ms := ms'; checkMsgs := msgs
      return Json.mkObj [("engineOk", good), ("ok", ok), ("ms", ms), ("checkMsgs", Json.arr checkMsgs),
        ("scripts", toJson finals), ("notes", toJson notes),
        ("fails", Json.arr fails), ("open", toJson opens), ("engineMs", t1 - t0),
        ("prof", Json.mkObj ((← profRef.get).toList.map fun (k, v) => (k, toJson v)))]
    let tasks ← cands.mapM mkTask
    let mut out : Array Json := #[]
    for t in tasks do
      match t.get with
      | .ok j => out := out.push j
      | .error e => out := out.push (Json.mkObj [("engineOk", false), ("error", toString e)])
    return out
  let header (out : Array Json) : Json :=
    Json.mkObj [("headerErrors", toJson hdrErrs), ("prefixErrors", Json.arr prefixErrs),
      ("declErrors", toJson declErrs), ("prefixMs", tp1 - tp0), ("nholes", holeInfos.size),
      ("results", Json.arr out)]
  match req.getObjValAs? String "serve" with
  | .error _ =>
    IO.println (header (← process cands rc0)).compress
    return 0
  | .ok dir =>
    -- daemon: each line arriving on <dir>/req.fifo names a request file; the answer goes to <file>.res
    IO.FS.writeFile (dir ++ "/ready") (header #[]).compress
    let fifo := dir ++ "/req.fifo"
    repeat
      let h ← IO.FS.Handle.mk fifo .read
      repeat
        let line ← h.getLine
        if line.isEmpty then break
        let path := line.trimAscii.toString
        if path == "quit" then IO.Process.exit 0
        let res ← try
            let rq ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
            let cs ← IO.ofExcept (rq.getObjValAs? (Array (Array String)) "candidates")
            let rc := { rc0 with
              repair := (rq.getObjValAs? Bool "repair").toOption.getD rc0.repair
              checkOnly := (rq.getObjValAs? Bool "checkOnly").toOption.getD false
              closers := (rq.getObjValAs? (Array String) "closers").toOption.getD rc0.closers
              maxRepairs := (rq.getObjValAs? Nat "maxRepairs").toOption.getD rc0.maxRepairs }
            pure (header (← process cs rc))
          catch e => pure (Json.mkObj [("error", toString e)])
        IO.FS.writeFile (path ++ ".res.tmp") res.compress
        IO.FS.rename (path ++ ".res.tmp") (path ++ ".res")
    return 0
