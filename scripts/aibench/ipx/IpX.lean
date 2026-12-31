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
  /-- explanation of a mismatch and lemmas that fit the goal -/
  hint : String := ""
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
  /-- flow notation: goals are introduced and destructed by the tool (at the start of the script and of
  every `·` block), `use`/`get` steps are available -/
  flow : Bool := false
  /-- (validation) flow steps without the automatic introduction at the start of scripts and blocks -/
  noEnter : Bool := false
  /-- on a failing apply step: list library lemmas whose conclusion matches the goal -/
  suggest : Bool := false
  /-- on a failing apply step: say where the lemma and the goal / a premise and its hypothesis differ -/
  explain : Bool := false
  /-- list lemmas that apply to the goal at every failing step (not only apply steps) -/
  suggestAll : Bool := false

structure RunState where
  edits : Array Edit := #[]
  notes : Array String := #[]
  fails : Array Failure := #[]
  nrepair : Nat := 0
  failed : Bool := false
  /-- a partially repaired step: (new source, its error) -/
  partial? : Option (String × String) := none
  /-- counter for temporary hypothesis names -/
  fresh : Nat := 0
  /-- flow mode: hypothesis types that `#` was tried on without success -/
  notPers : Std.HashSet String := {}
  /-- resource tracking (flow mode): the hypothesis names of a goal -/
  hypsOf : Std.HashMap MVarId (Array String) := {}
  /-- … and the hypotheses its ancestors had that it no longer has: (name, line, source of the step) -/
  gone : Std.HashMap MVarId (Array (String × Nat × String)) := {}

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

/-- an edit that is part of running the script as written (not a repair) -/
def addEditQ (a b : Nat) (text : String) : EngM Unit :=
  modify fun s => { s with edits := s.edits.push ⟨a, b, text⟩ }

def addFail (line : Nat) (src msg state : String) (lemmas : String := "") (hint : String := "") : EngM Unit :=
  modify fun s => { s with fails := s.fails.push ⟨line, src, msg, state, lemmas, hint⟩, failed := true }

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

def tryRepairs (t : Syntax) (err : StepErr) (isLast : Bool) (src? : Option String := none) : EngM Bool := do
  let cfg ← read
  unless cfg.repair do return false
  -- a speculative continuation only asks whether the rest works as written (cheap)
  if cfg.speculating then return false
  if (← get).nrepair ≥ cfg.maxRepairs then return false
  if cfg.repairDeadline != 0 && (← IO.monoMsNow) > cfg.repairDeadline then return false
  let (a, b) := stxRange t
  let col := colOf cfg a
  let src := src?.getD (dedent (sub cfg.script a b) col)
  let line := lineOf cfg a
  let mut tph ← IO.monoMsNow
  -- 0. flow mode: pure facts live in the Lean context; a line that names one as a hypothesis means `%h`
  if cfg.flow then
    for key in ["unknown hypothesis ", "invalid hypothesis "] do
      let parts := err.msg.splitOn key
      if parts.length > 1 then
        let n := ((parts[1]!).takeWhile fun c => c.isAlphanum || c == '_' || c == '\'' || c.toNat > 127).toString
        let inCtx ← (do
          let some g := (← Tactic.getUnsolvedGoals).head? | pure false
          g.withContext do return (← getLCtx).any fun d => d.userName.toString == n)
        if !n.isEmpty && inCtx then
          let src' := (replaceWord src n ("%" ++ n)).replace "%%" "%"
          if src' != src && (← tryText src') then
            addEdit a b (reindent src' col) s!"`{n}` is a pure fact (in the Lean context): `%{n}`"
            return true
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
    let e? ← if src?.isSome && src == src0 then pure (some err)
      else if src == src0 then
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


/-! ### Flow notation

The context is kept flat by the tool: goals are introduced and every `∗`, `∃`, pure and persistent
hypothesis is destructed, the pieces being named in order of appearance. `use`/`get` name resources as a
set; the tool finds the assignment to premises. Everything is expanded to plain IPM tactics. -/

def collapseWs (s : String) : String :=
  " ".intercalate (((s.split fun c => c == ' ' || c == '\n' || c == '\t').toList.map (·.toString)).filter (· != ""))

/-- Proof-mode view of the main goal of a printed state: hypotheses (intuitionistic?, name, type) and the
conclusion. For a goal that is not in proof mode: no hypotheses and the Lean goal as conclusion. -/
def pmView (st : String) : Array (Bool × String × String) × String := Id.run do
  let g := (st.splitOn "\n\n").headD ""
  let ls := (g.splitOn "\n").toArray
  let some ti := ls.findIdx? (·.startsWith "⊢") | return (#[], "")
  let head := ((ls[ti]!).drop 1).toString.trimAscii.toString
  let rest := (ls.extract (ti + 1) ls.size)
  if !head.isEmpty then
    return (#[], collapseWs (" ".intercalate (head :: rest.toList)))
  let mut hyps : Array (Bool × String × String) := #[]
  let mut cur : Option (Bool × String) := none
  let mut buf := ""
  let mut concl := ""
  let mut inConcl := false
  for l in rest do
    if inConcl then concl := concl ++ " " ++ l
    else if l.startsWith "  ⊢" then
      if let some (p, n) := cur then hyps := hyps.push (p, n, collapseWs buf)
      cur := none; inConcl := true; concl := (l.drop 3).toString
    else if l.startsWith "  ∗" || l.startsWith "  □" then
      if let some (p, n) := cur then hyps := hyps.push (p, n, collapseWs buf)
      let parts := (l.drop 3).toString.splitOn " :"
      cur := some (l.startsWith "  □", (parts.headD "").trimAscii.toString)
      buf := " :".intercalate parts.tail!
    else buf := buf ++ " " ++ l
  return (hyps, collapseWs concl)

inductive Shape where
  | ex (binder : String) | all (binder : String) | sep | conj | pure | wand | other
  deriving Inhabited

def isOpenB (c : Char) : Bool := c == '(' || c == '[' || c == '{' || c == '⟨' || c == '⌜' || c == '⟦'
def isCloseB (c : Char) : Bool := c == ')' || c == ']' || c == '}' || c == '⟩' || c == '⌝' || c == '⟧'

/-- `iprop(P)` ↦ `P` -/
def stripIprop (s0 : String) : String := Id.run do
  let s := s0.trimAscii.toString
  unless s.startsWith "iprop(" && s.endsWith ")" do return s
  let cs := s.toList.toArray
  let mut depth : Nat := 0
  for i in [5:cs.size] do
    let c := cs[i]!
    if isOpenB c then depth := depth + 1
    else if isCloseB c then
      depth := depth - 1
      if depth == 0 && i + 1 < cs.size then return s
  return ((s.drop 6).toString.dropEnd 1).toString.trimAscii.toString

/-- the part of `s` in front of the first binder outside brackets (a binder scopes over the rest) -/
def topCut (s : String) : String := Id.run do
  let cs := s.toList.toArray
  let mut depth : Nat := 0
  for i in [0:cs.size] do
    let c := cs[i]!
    if isOpenB c then depth := depth + 1
    else if isCloseB c then depth := depth - 1
    else if depth == 0 && i > 0 && (c == '∃' || c == '∀' || c == 'λ') then
      return String.ofList (cs.extract 0 i).toList
  return s

/-- does `op` occur in `s` outside all brackets? -/
def hasTop (s op : String) : Bool := Id.run do
  let cs := s.toList.toArray
  let os := op.toList.toArray
  let mut depth : Nat := 0
  for i in [0:cs.size] do
    let c := cs[i]!
    if depth == 0 && i + os.size ≤ cs.size && (List.range os.size).all (fun k => cs[i + k]! == os[k]!) then
      return true
    if isOpenB c then depth := depth + 1
    else if isCloseB c then depth := depth - 1
  return false

def binderOf (s : String) : String :=
  let t := ((s.drop 1).toString.dropWhile (· == '.')).toString.trimAsciiStart.toString
  let t := if t.startsWith "(" then (t.drop 1).toString else t
  (t.takeWhile fun c => c != ' ' && c != ',' && c != ':' && c != ')').toString

partial def shapeOf (ty : String) : Shape := Id.run do
  let s := stripIprop ty
  if s.startsWith "▷ (" && s.endsWith ")" && (stripIprop ("iprop" ++ (s.drop 2).toString)) != ("iprop" ++ (s.drop 2).toString) then
    return shapeOf (stripIprop ("iprop" ++ (s.drop 2).toString))
  if s.startsWith "∃ " || s.startsWith "∃.. " then return .ex (binderOf s)
  if s.startsWith "∀ " || s.startsWith "∀.. " then return .all (binderOf s)
  let t := topCut s
  if [" ∗-∗ ", " ⊣⊢ ", " ↔ ", " ∨ "].any (hasTop t) then return .other
  if [" -∗ ", " → ", "=∗ ", " ⊢ "].any (hasTop t) then return .wand
  if hasTop t " ∗ " then return .sep
  if hasTop t " ∧ " then return .conj
  if (s.startsWith "⌜" || s.startsWith "<affine> ⌜") && s.endsWith "⌝" then return .pure
  return .other

def nameUsed (st n : String) : Bool :=
  (st.splitOn s!"∗{n} :").length > 1 || (st.splitOn s!"□{n} :").length > 1 ||
  (("\n" ++ st).splitOn s!"\n{n} ").length > 1 || (st.splitOn s!" {n} :").length > 1

structure FlatSt where
  /-- names given by the author that are not assigned yet -/
  names : List String
  used : Array String := #[]
  /-- the pieces: (name, pure?) -/
  leaves : Array (String × Bool) := #[]
  /-- tactics run so far -/
  lines : Array String := #[]
  /-- how many definitions may still be looked through (what is not syntactically a `∗`/`∃`/∀/wand) -/
  deep : Nat := 0
  /-- the author gave names: introduce only as long as there are names left -/
  named : Bool := false
  /-- how many layers of a hypothesis are destructed -/
  maxDepth : Nat := 99
  /-- pieces that got no name from the author -/
  unnamed : Nat := 0
  /-- a destructible hypothesis was left whole because of `maxDepth` -/
  cut : Bool := false
  /-- go under a `▷` in front of the goal when names are left -/
  later : Bool := false
  /-- a `▷` was in front of the goal while names were left -/
  sawLater : Bool := false

abbrev FlatM := StateT FlatSt EngM

def FlatSt.good (fs : FlatSt) : Bool := fs.names.isEmpty && fs.unnamed == 0

def freshTmp : EngM String := do
  let n := (← get).fresh
  modify fun s => { s with fresh := n + 1 }
  return s!"_f{n}"

def flog (msg : String) : IO Unit := do
  if let some f ← IO.getEnv "IPX_FLOWLOG" then
    let h ← IO.FS.Handle.mk f .append
    h.putStrLn msg

def flatRun (text : String) (maxHb : Nat := 400) : FlatM Bool := do
  let t0 ← IO.monoMsNow
  let ok ← (tryText text maxHb : EngM Bool)
  if let some f ← IO.getEnv "IPX_FLOWLOG" then
    let h ← IO.FS.Handle.mk f .append
    h.putStrLn s!"{(← IO.monoMsNow) - t0}ms {ok} {text}"
  if ok then
    modify fun s => { s with lines := s.lines.push text }
    return true
  return false

def validName (n : String) : Bool :=
  !n.isEmpty && n != "_" && !n.contains '✝' && n.all (fun c => c.isAlphanum || c == '_' || c == '\'' || c.toNat > 127)

/-- the name the next piece gets: the author's next name, else `dflt` when free, else `H1`, `H2`… / `h1`… -/
def peekName (pure : Bool) (dflt : Option String := none) : FlatM String := do
  let fs ← get
  if let n :: _ := fs.names then
    if validName n then return n
  let st ← (ppState : EngM String)
  if let some d := dflt then
    if validName d && !nameUsed st d && !fs.used.contains d then return d
  let pref := if pure then "h" else "H"
  let mut k := 1
  while nameUsed st s!"{pref}{k}" || fs.used.contains s!"{pref}{k}" do k := k + 1
  return s!"{pref}{k}"

def commitName (n : String) (pure : Bool) : FlatM Unit :=
  modify fun s => { s with unnamed := if s.names.isEmpty then s.unnamed + 1 else s.unnamed,
                           names := s.names.drop 1, used := s.used.push n, leaves := s.leaves.push (n, pure) }

def tuplePat (l r : String) : String :=
  if r.startsWith "⟨" then s!"⟨{l}, {(r.drop 1).toString}" else s!"⟨{l}, {r}⟩"

/-- Destruct hypothesis `h` (at most `maxDepth` layers); returns the pattern that does it in one `icases`. -/
partial def flatHyp (h : String) (depth : Nat := 0) (persTried : Bool := false) : FlatM String := do
  let st ← (ppState : EngM String)
  let (hyps, _) := pmView st
  let some (pers, _, ty) := hyps.find? (·.2.1 == h) | leaf h
  let limit := depth ≥ (← get).maxDepth
  match shapeOf ty with
  | .ex b =>
    if limit then return ← cutLeaf h pers persTried
    let x ← peekName true (some b)
    let t ← (freshTmp : EngM String)
    if ← flatRun s!"icases {h} with ⟨%{x}, {t}⟩" then
      commitName x true
      return tuplePat s!"%{x}" (← flatHyp t (depth + 1))
    persOrLeaf h depth pers persTried
  | .sep | .conj =>
    if limit then return ← cutLeaf h pers persTried
    let l ← (freshTmp : EngM String)
    let r ← (freshTmp : EngM String)
    if ← flatRun s!"icases {h} with ⟨{l}, {r}⟩" then
      let pl ← flatHyp l (depth + 1)
      let pr ← flatHyp r (depth + 1)
      return tuplePat pl pr
    persOrLeaf h depth pers persTried
  | .pure =>
    let n ← peekName true
    if ← flatRun s!"icases {h} with %{n}" then
      commitName n true
      return s!"%{n}"
    persOrLeaf h depth pers persTried
  | _ =>
    if (← get).deep > 0 && limit && (← get).names.length ≥ 2 then
      modify fun s => { s with cut := true }
    if (← get).deep > 0 && !limit && (← get).names.length ≥ 2 then
      let x ← peekName true
      let t ← (freshTmp : EngM String)
      if ← flatRun s!"icases {h} with ⟨%{x}, {t}⟩" then
        modify fun s => { s with deep := s.deep - 1 }
        commitName x true
        return tuplePat s!"%{x}" (← flatHyp t (depth + 1))
      let l ← (freshTmp : EngM String)
      let r ← (freshTmp : EngM String)
      if ← flatRun s!"icases {h} with ⟨{l}, {r}⟩" then
        modify fun s => { s with deep := s.deep - 1 }
        let pl ← flatHyp l (depth + 1)
        let pr ← flatHyp r (depth + 1)
        return tuplePat pl pr
      -- a definition that the instances do not see through: unfold it
      let head := ((stripIprop ty).takeWhile fun c => c.isAlphanum || c == '_' || c == '.' || c == '\'').toString
      if !head.isEmpty && !(head.get 0).isDigit then
        if ← flatRun s!"iunfold {head} at {h}" then
          modify fun s => { s with deep := s.deep - 1 }
          return ← flatHyp h depth persTried
    persOrLeaf h depth pers persTried
where
  leaf (h : String) : FlatM String := do
    let n ← peekName false
    if n != h then
      unless ← flatRun s!"irename {h} => {n}" do
        commitName h false
        return h
    commitName n false
    return n
  cutLeaf (h : String) (pers persTried : Bool) : FlatM String := do
    modify fun s => { s with cut := true }
    persOrLeaf h 1000 pers persTried
  persOrLeaf (h : String) (depth : Nat) (pers persTried : Bool) : FlatM String := do
    if !pers && !persTried then
      let ty := (((pmView (← (ppState : EngM String))).1.find? (·.2.1 == h)).map (·.2.2)).getD ""
      let known := (← (get : EngM RunState)).notPers.contains ty
      if !known then
        let t ← (freshTmp : EngM String)
        if ← flatRun s!"icases {h} with #{t}" 200 then
          return "#" ++ (← flatHyp t depth true)
        if !ty.isEmpty then
          modifyThe RunState fun s => { s with notPers := s.notPers.insert ty }
    leaf h

/-- Introduce the main goal (∀, wands, entailments); returns the `iintro` patterns. -/
partial def flatIntro (pats : Array String := #[]) (fuel : Nat := 40) : FlatM (Array String) := do
  if fuel == 0 then return pats
  if (← get).named && (← get).names.isEmpty then return pats
  let st ← (ppState : EngM String)
  let (_, concl0) := pmView st
  let concl := if concl0.startsWith "⊢ " then (concl0.drop 2).toString else concl0
  match shapeOf concl with
  | .all b =>
    let x ← peekName true (some b)
    if ← flatRun s!"iintro %{x}" then
      commitName x true
      flatIntro (pats.push s!"%{x}") (fuel - 1)
    else return pats
  | .wand =>
    let t ← (freshTmp : EngM String)
    if ← flatRun s!"iintro {t}" then
      let p ← flatHyp t
      flatIntro (pats.push p) (fuel - 1)
    else
      -- an implication of Lean (the goal is not an entailment yet)
      let x ← peekName true
      if ← flatRun s!"iintro %{x}" then
        commitName x true
        flatIntro (pats.push s!"%{x}") (fuel - 1)
      else return pats
  | _ =>
    -- names are left: the author expects more to introduce — go under a `▷`
    if !(← get).names.isEmpty && (stripIprop concl).startsWith "▷" then
      modify fun s => { s with sawLater := true }
    if (← get).later && !(← get).names.isEmpty && (stripIprop concl).startsWith "▷" then
      if ← flatRun "iintro !>" then return ← flatIntro (pats.push "!>") (fuel - 1)
    if (← get).deep > 0 && !(← get).names.isEmpty then
      let x ← peekName true
      if ← flatRun s!"iintro %{x}" then
        modify fun s => { s with deep := s.deep - 1 }
        commitName x true
        return ← flatIntro (pats.push s!"%{x}") (fuel - 1)
      let t ← (freshTmp : EngM String)
      if ← flatRun s!"iintro {t}" then
        modify fun s => { s with deep := s.deep - 1 }
        let p ← flatHyp t
        return ← flatIntro (pats.push p) (fuel - 1)
      -- a definition in front of the goal that the instances do not see through: unfold it
      let head := ((stripIprop concl).takeWhile fun c => c.isAlphanum || c == '_' || c == '.' || c == '\'').toString
      if !head.isEmpty && !(head.get 0).isDigit && head != "WP" then
        if ← flatRun s!"iunfold {head}" then
          modify fun s => { s with deep := s.deep - 1 }
          return ← flatIntro (pats.push s!"@unfold {head}") (fuel - 1)
    return pats

/-- Run a flat introduction/destruction. Without names: completely. With the author's names: the number
of names decides how deep hypotheses are destructed — the shallowest reading in which every piece has a
name (first without looking through definitions, then with). When no reading fits, the complete
destruction is returned (its `good` is false) for the report. -/
def flatNamed {α} (act : FlatM α) (names : List String) : EngM (α × FlatSt) := do
  if names.isEmpty then return ← act.run { names := [] }
  let sv ← Tactic.saveState
  let mut sawLater := false
  let mut full : Option (α × FlatSt × Tactic.SavedState) := none
  for later in [false, true] do
    if later && !sawLater then break
    for dd in [0, 1, 2] do
      let mut usedDeep := false
      for d in [0, 1, 2, 3, 4, 5, 6, 99] do
        sv.restore (restoreInfo := false)
        let r ← act.run { names := names, named := true, maxDepth := d, deep := dd, later }
        if r.2.good then return r
        sawLater := sawLater || r.2.sawLater
        usedDeep := usedDeep || r.2.deep < dd
        -- deeper readings are the same when nothing was cut off
        if !r.2.cut then
          if full.isNone || r.2.leaves.size > (full.map (·.2.1.leaves.size)).getD 0 then
            full := some (r.1, r.2, ← Tactic.saveState)
          break
      -- more look-throughs change nothing when none was possible
      if dd > 0 && !usedDeep then break
  -- no reading fits: the most complete destruction, for the report
  match full with
  | some (x, fs, st) => st.restore (restoreInfo := false); return (x, fs)
  | none =>
    sv.restore (restoreInfo := false)
    act.run { names := names, named := true, later := true }

def misfit (names : List String) (fs : FlatSt) (rep : String) : String :=
  s!"`as {" ".intercalate names}`: {names.length} name(s) fit no reading of this (give one name per piece, or one name for a hypothesis you want whole; `_` for a piece you do not need). Completely destructed there are {fs.leaves.size} piece(s), in order:\n{rep}"

/-- the pieces a flow step produced, with their types (for reports) -/
def leavesReport (leaves : Array (String × Bool)) : EngM String := do
  let st ← ppState
  let (hyps, _) := pmView st
  let lctx := ((st.splitOn "\n\n").headD "").splitOn "\n"
  let mut out : Array String := #[]
  for (n, pure) in leaves do
    if pure then
      let l := (lctx.find? fun l => l.startsWith s!"{n} : " || (l.splitOn s!" {n} : ").length > 1).getD ""
      let ty := ((l.splitOn " : ").drop 1 |> " : ".intercalate)
      out := out.push s!"  {n} : {ty.take 160}   (pure)"
    else
      let ty := match hyps.find? (·.2.1 == n) with | some (_, _, t) => t | none => ""
      out := out.push s!"  {n} : {ty.take 200}"
  return "\n".intercalate out.toList

def isRawIntro (kw : String) : Bool :=
  ["iintro", "intro", "intros", "rintro", "istart", "induction", "revert", "irevert", "flat", "iintros"].contains kw

/-- Use the one-line form `combined` when it reproduces the state reached step by step; otherwise keep the
steps. `sv` is the state before, the current state is the one after the steps. Returns the text. -/
def chooseText (sv : Tactic.SavedState) (combined : String) (steps : Array String) : EngM String := do
  let after ← Tactic.saveState
  if (combined.splitOn "@unfold").length > 1 then return "\n".intercalate steps.toList
  let pp ← ppState
  sv.restore (restoreInfo := false)
  if (← tryText combined) && (← ppState) == pp then return combined
  after.restore (restoreInfo := false)
  return "\n".intercalate steps.toList

/-- Flow mode: introduce and destruct the goal at the start of the script / of a `·` block (unless the
author starts with an introduction of their own). The text is inserted at byte `at`. -/
def flowEnter (pos col : Nat) (stepSrcs : Array String) : EngM Bool := do
  let cfg ← read
  unless cfg.flow && !cfg.noEnter do return false
  if (← Tactic.getUnsolvedGoals).isEmpty then return false
  let sv ← Tactic.saveState
  let (pats, fs) ← (flatIntro).run { names := [] }
  if pats.isEmpty then
    sv.restore (restoreInfo := false)
    return false
  -- A script that introduces the goal itself (an intro step before any step that uses a name of the
  -- introduced state) starts from the goal as stated.
  let names := fs.leaves.map (·.1)
  let mut own := false
  let mut first := true
  for src in stepSrcs do
    let kw := firstWord src
    if ["iintro", "intro", "intros", "rintro", "istart", "iintros"].contains kw || (first && isRawIntro kw) then
      own := true
      break
    first := false
    let words := (src.split fun c => !(c.isAlphanum || c == '_' || c == '\'' || c.toNat > 127)).toList.map (·.toString)
    if names.any (words.contains ·) then break
  if own then
    sv.restore (restoreInfo := false)
    return false
  let text ← chooseText sv ("iintro " ++ " ".intercalate pats.toList) fs.lines
  addEditQ pos pos (reindent text col ++ "\n" ++ "".pushn ' ' col)
  -- true: the script uses none of the introduced names (it may be written for the goal as stated)
  let all := " ".intercalate stepSrcs.toList
  let words := (all.split fun c => !(c.isAlphanum || c == '_' || c == '\'' || c.toNat > 127)).toList.map (·.toString)
  return !(fs.leaves.filter (!·.2)).any fun (n, _) => words.contains n

/-- resource lists to try for `T : r1 r2 …`: as written, the hypotheses in other orders, all in one group -/
def specVariants (res : Array String) : Array String := Id.run do
  if res.isEmpty then return #[""]
  let join (xs : Array String) : String := " $$ " ++ " ".intercalate xs.toList
  let mut out : Array String := #[join res]
  let hidx := (List.range res.size).filter fun i => !(res[i]!).startsWith "%" && !(res[i]!).startsWith "["
  let hs := hidx.map (res[·]!)
  let withHyps (perm : List String) : Array String := Id.run do
    let mut r := res
    for (i, h) in hidx.zip perm do r := r.set! i h
    return r
  if hs.length == 2 then
    out := out.push (join (withHyps [hs[1]!, hs[0]!]))
  if hs.length == 3 then
    for p in [[2,1,0],[1,0,2],[0,2,1]] do
      out := out.push (join (withHyps (p.map (hs[·]!))))
  if hs.length ≥ 2 then
    if hs.length == res.size - (res.filter (·.startsWith "%")).size then
      let pures := (res.filter (·.startsWith "%"))
      out := out.push (join (pures.push ("[" ++ " ".intercalate hs ++ "]")))
  return out

/-- hypothesis names in a proof-mode goal: the `name` annotations of its context (no pretty-printing) -/
partial def hypNamesOf (e : Expr) (acc : Array String) : Array String :=
  match e with
  | .mdata d b =>
    match d.find `name with
    | some (.ofName n) => acc.push n.toString
    | _ => hypNamesOf b acc
  | .app f a => hypNamesOf a (hypNamesOf f acc)
  | _ => acc

def goalHyps (g : MVarId) : EngM (Array String) := do
  if let some h := (← get).hypsOf[g]? then return h
  let h := hypNamesOf (← instantiateMVars (← g.getType)) #[]
  modify fun s => { s with hypsOf := s.hypsOf.insert g h }
  return h

/-- After a step on main goal `g0`: record for every goal it created which hypotheses of `g0` are gone. -/
def trackGone (g0 : MVarId) (before : List MVarId) (line : Nat) (src : String) : EngM Unit := do
  let h0 ← goalHyps g0
  let inherited := ((← get).gone[g0]?).getD #[]
  for g in (← Tactic.getUnsolvedGoals) do
    if before.contains g then continue
    let hg ← goalHyps g
    let mut gn := inherited.filter fun (n, _, _) => !hg.contains n
    for n in h0 do
      if !hg.contains n && !n.startsWith "_f" && !gn.any (·.1 == n) then gn := gn.push (n, line, src)
    modify fun s => { s with gone := s.gone.insert g gn }

/-- Names used in `src` that an earlier step removed from the context of goal `g`. -/
def goneNote (g : MVarId) (src : String) : EngM String := do
  let gn := ((← get).gone[g]?).getD #[]
  if gn.isEmpty then return ""
  let words := (src.split fun c => !(c.isAlphanum || c == '_' || c == '\'' || c.toNat > 127)).toList.map (·.toString)
  let hits := gn.filter fun (n, _, _) => words.contains n
  if hits.isEmpty then return ""
  return "\n" ++ "\n".intercalate (hits.toList.map fun (n, l, s) =>
    s!"(hypothesis `{n}` is not in the context of this goal any more: L{l} `{s.take 80}` used it up or gave it to another goal)")

/-- A flow step `use T : R… as N…` / `get T : R… as N…`: find the IPM tactic that does it, destruct what
it yields, and write the plain tactics into the script. -/
def runFlow (t : Syntax) (isGet : Bool) (_nextKw : String) : EngM Bool := do
  let cfg ← read
  let (a, b) := stxRange t
  let col := colOf cfg a
  let line := lineOf cfg a
  let srcLine := ((sub cfg.script a b).takeWhile (· != '\n')).toString
  let piece (x : Syntax) : String := let (p, q) := stxRange x; collapseWs (sub cfg.script p q)
  let term := piece t[1]
  let res0 : Array String := if t[2].getNumArgs > 0 then t[2][1].getArgs.map piece else #[]
  let names : List String := if t[3].getNumArgs > 0 then (t[3][1].getArgs.map piece).toList else []
  let sv ← Tactic.saveState
  let gs0 ← Tactic.getUnsolvedGoals
  let st0 ← ppState
  let (hyps0, _) := pmView st0
  -- fallback: a resource that is a Lean hypothesis (a pure fact, a variable) is passed as `%h`
  let lctxNames ← (do
    let some g := gs0.head? | pure #[]
    g.withContext do
      return (← getLCtx).foldl (fun acc d => if d.isImplementationDetail then acc else acc.push d.userName.toString) #[])
  let res := res0.map fun r =>
    if !r.startsWith "%" && !r.startsWith "[" && !hyps0.any (·.2.1 == r) && lctxNames.contains r then "%" ++ r else r
  let variants := specVariants res0 ++ (if res != res0 then specVariants res else #[])
  let isHyp := hyps0.any (·.2.1 == term)
  let tmp ← freshTmp
  let mk (v : String) : String :=
    if isGet then (if isHyp then s!"icases {term}{v} with {tmp}" else s!"ihave {tmp} := {term}{v}")
    else s!"iapply {term}{v}"
  -- 1. the tactic itself: the resources as written; in other orders or as one group when the error is
  -- about the resources (not when the lemma does not fit or does not elaborate)
  let mut hv : Option (String × Option String) := none
  let primary := mk variants[0]!
  let mut err0 : Option StepErr := none
  match ← tryTextErr primary 6000 with
  | none => hv := some (primary, some variants[0]!)
  | some e => err0 := some e
  let resIssue (e : Option StepErr) : Bool :=
    let msg := (e.map (·.msg)).getD ""
    ["IntoWand", "hypothesis", "cannot frame", "spatial context"].any fun k => (msg.splitOn k).length > 1
  if hv.isNone && resIssue err0 then
    for v in variants.extract 1 variants.size do
      if hv.isNone then
        if ← tryText (mk v) 6000 then hv := some (mk v, some v)
  let concl0 := (pmView st0).2
  let isWp := ((stripIprop concl0).splitOn "WP ").length > 1 || ((stripIprop concl0).splitOn "WPi ").length > 1
  if hv.isNone && (isGet || isWp) then
    -- `wp_apply` binds an evaluation context; `imod` gives the term the goal's modality to elaborate against
    let alt := if isGet then "imod" else "wp_apply"
    let sfx := if isGet then s!" with {tmp}" else ""
    let mut errA : Option StepErr := none
    match ← tryTextErr s!"{alt} {term}{variants[0]!}{sfx}" 6000 with
    | none => hv := some (s!"{alt} {term}{variants[0]!}{sfx}", some variants[0]!)
    | some e => errA := some e
    if hv.isNone && resIssue errA then
      for v in variants.extract 1 variants.size do
        if hv.isNone then
          if ← tryText s!"{alt} {term}{v}{sfx}" 6000 then hv := some (s!"{alt} {term}{v}{sfx}", some v)
  if hv.isNone then
    match err0 with
    | none => pure ()
    | some err =>
      let ne := (← get).edits.size
      modify fun st => { st with partial? := none }
      if ← tryRepairs t err false (src? := some primary) then
        -- the repair recorded its text as an edit of this step: take it back (it is extended below)
        let eds := (← get).edits
        hv := some (dedent ((eds[ne]?.map (·.text)).getD primary) col, none)
        modify fun st => { st with edits := st.edits.extract 0 ne }
      else
        modify fun st => { st with partial? := none }
        let extra := if variants.size > 1 then
          "\n(the hypotheses after `:` were also tried in the other orders and as one group)" else ""
        let lem ← try usedLemmaSigs srcLine catch _ => pure ""
        addFail line srcLine s!"as `{primary.replace tmp "_"}`: {err.msg}{extra}" st0 lem
        return false
  let some (headText0, v?) := hv | return false
  if isGet then
    -- 2. destruct the result (in the goal that holds it: premises given as `[..]` come first)
    let getWith (headTxt : String) : EngM (Option (String × FlatSt × Bool × String)) := do
      sv.restore (restoreInfo := false)
      unless ← tryText headTxt 6000 do return none
      let gs1 ← Tactic.getUnsolvedGoals
      let mut holder : Option MVarId := none
      let mut ty := ""
      for g in gs1 do
        if holder.isNone then
          if let some (_, _, ty') := (pmView ((← Meta.ppGoal g).pretty 110)).1.find? (·.2.1 == tmp) then
            holder := some g
            ty := ty'
      let focused := holder.isSome && holder != gs1.head?
      if focused then Tactic.setGoals [holder.get!]
      let (pat, fs) ← flatNamed (flatHyp tmp) names
      return some (pat, fs, focused, stripIprop ty)
    let some r1 ← getWith headText0
      | do addFail line srcLine s!"internal: `{headText0}` failed" st0; return false
    let mut headText := headText0
    let mut r := r1
    -- a modality in front of the result is eliminated when the goal allows it
    let modal := ["|==>", "|={", "◇", "▷", "fupd ", "bupd "].any (r1.2.2.2.startsWith ·)
    if let some v := v? then
      if (modal || !r1.2.1.good) && !headText0.startsWith "imod" then
        let m := s!"imod {term}{v} with {tmp}"
        match ← getWith m with
        | some r2 =>
          if r2.2.1.good || !r1.2.1.good then
            headText := m
            r := r2
          else
            r := (← getWith headText0).getD r1
        | none => r := (← getWith headText0).getD r1
    let (pat, fs, focused, _) := r
    if !fs.good then
      let rep ← leavesReport fs.leaves
      sv.restore (restoreInfo := false)
      addFail line srcLine (misfit names fs rep) st0
      return false
    if focused then
      sv.restore (restoreInfo := false)
      let text := replaceWord headText tmp pat
      unless ← tryText text 6000 do
        addFail line srcLine s!"internal: `{text}` failed" st0
        return false
      addEditQ a b (reindent text col)
      return true
    let text ← chooseText sv (replaceWord headText tmp pat) (#[headText] ++ fs.lines)
    addEditQ a b (reindent text col)
    return true
  else
    -- 2. with names: introduce the goal the application left
    let mut headText := headText0
    let mut newGoals := (← Tactic.getUnsolvedGoals).filter fun g => !gs0.contains g
    if newGoals.length > 1 && !names.isEmpty && !headText.startsWith "wp_apply" then
      -- several goals: `wp_apply` designates one (the last, the continuation)
      if let some v := v? then
        let after ← Tactic.saveState
        sv.restore (restoreInfo := false)
        if ← tryText s!"wp_apply {term}{v}" 6000 then
          headText := s!"wp_apply {term}{v}"
          newGoals := (← Tactic.getUnsolvedGoals).filter fun g => !gs0.contains g
        else after.restore (restoreInfo := false)
    let mut text := headText
    if names.isEmpty then
      pure ()
    else if newGoals.length > 1 then
      unless headText.startsWith "wp_apply" do
        let stH ← ppState
        sv.restore (restoreInfo := false)
        addFail line srcLine s!"`as {" ".intercalate names}`: this leaves {newGoals.length} goals, so there is no single goal to introduce — write one `·` block per goal and name what each introduces with `flat …`" stH
        return false
      Tactic.setGoals [newGoals.getLast!]
      let stH ← ppState
      let (pats, fs) ← flatNamed (flatIntro) names
      if !fs.good then
        let rep ← leavesReport fs.leaves
        sv.restore (restoreInfo := false)
        addFail line srcLine (misfit names fs rep) stH
        return false
      sv.restore (restoreInfo := false)
      text := headText ++ " with " ++ " ".intercalate pats.toList
      unless ← tryText text 6000 do
        addFail line srcLine s!"internal: `{text}` failed" stH
        return false
    else if newGoals.length == 1 && (← Tactic.getUnsolvedGoals).head? == newGoals.head? then
      let svH ← Tactic.saveState
      let stH ← ppState
      let (pats, fs) ← flatNamed (flatIntro) names
      if !fs.good then
        let rep ← leavesReport fs.leaves
        sv.restore (restoreInfo := false)
        addFail line srcLine (misfit names fs rep ++ "\n(a goal under a modality other than `▷` is not introduced: `imodintro` first, then `flat …`)") stH
        return false
      if !pats.isEmpty then
        let itext ← chooseText svH ("iintro " ++ " ".intercalate pats.toList) fs.lines
        text := text ++ "\n" ++ itext
    else
      sv.restore (restoreInfo := false)
      addFail line srcLine s!"`as {" ".intercalate names}`: this step leaves no new goal to introduce (it closes the goal)" st0
      return false
    addEditQ a b (reindent text col)
    return true

/-- `flat N…`: introduce the goal and destruct what it introduces, naming the pieces in order. -/
def runFlat (t : Syntax) : EngM Bool := do
  let cfg ← read
  let (a, b) := stxRange t
  let col := colOf cfg a
  let line := lineOf cfg a
  let srcLine := ((sub cfg.script a b).takeWhile (· != '\n')).toString
  let names : List String := (t[1].getArgs.map fun x =>
    let (p, q) := stxRange x; collapseWs (sub cfg.script p q)).toList
  let sv ← Tactic.saveState
  let st0 ← ppState
  let (pats, fs) ← flatNamed (flatIntro) names
  if !fs.good && !names.isEmpty then
    let rep ← leavesReport fs.leaves
    sv.restore (restoreInfo := false)
    let what := if fs.leaves.isEmpty then "there is nothing to introduce in this goal (no ∀, wand or `▷` in front)"
      else misfit names fs rep
    addFail line srcLine what st0
    return false
  if pats.isEmpty then
    addEditQ a b "skip"
    return true
  let text ← chooseText sv ("iintro " ++ " ".intercalate pats.toList) fs.lines
  addEditQ a b (reindent text col)
  return true

/-! ## Hints for a failing apply step

* `suggest`: the library lemmas whose conclusion matches the current goal (found in a discrimination tree
  of all lemma conclusions, confirmed by running `iapply`), and among them those after which the failing
  step applies;
* `explain`: where the conclusion of the lemma and the goal, or a premise and the hypothesis given for it,
  first differ.

Nothing here knows particular lemmas or connectives beyond entailment, wand, ∀ and the list of modalities. -/

def cEntails : Name := `Iris.BI.BIBase.Entails
def cEmpValid : Name := `Iris.BI.BIBase.EmpValid
def cBiEntails : Name := `Iris.BI.BIBase.BiEntails
def cWand : Name := `Iris.BI.BIBase.wand
def cForall : Name := `Iris.BI.BIBase.forall
def cEntails' : Name := `Iris.ProofMode.Entails'
def cIrisHyp : Name := `Iris.ProofMode.IrisHyp

def modalityName? (e : Expr) : Option String :=
  match e.getAppFn with
  | .const n _ =>
    let last := (n.components.getLast?.map toString).getD ""
    if (`Iris).isPrefixOf n && e.getAppNumArgs ≥ 3 &&
        ["later", "laterN", "fupd", "bupd", "persistently", "intuitionistically", "except0", "plainly",
         "affinely", "absorbingly"].contains last then some last else none
  | _ => none

structure LemEntry where
  name : Name
  /-- "", ".mp" or ".mpr" -/
  proj : String
  /-- number of concrete symbols in the conclusion pattern -/
  spec : Nat
  /-- the project-specific constants in the conclusion (not connectives, modalities, types, instances) -/
  consts : Array Name := #[]
  /-- the modalities in front of the conclusion that were left out of the pattern ("" = none) -/
  mods : String := ""
  deriving BEq, Inhabited

structure HintIndex where
  tree : DiscrTree LemEntry := {}
  /-- by the head constant of the conclusion -/
  byRoot : Std.HashMap Name (Array LemEntry) := {}

initialize hintIndex : IO.Ref (Option HintIndex) ← IO.mkRef none

/-- The conclusions a BI proposition offers to `iapply`: after each `P -∗ ·` / `∀ x, ·` stripped, with the
premises stripped so far (∀s become metavariables). The last entry is the innermost conclusion. -/
partial def stripStages (q : Expr) (prem : Array Expr) (acc : Array (Expr × Array Expr) := #[]) (fuel : Nat := 24)
    (unfold : Bool := false) : MetaM (Array (Expr × Array Expr)) := do
  let q := (← instantiateMVars q).consumeMData
  let acc := acc.push (q, prem)
  if fuel == 0 then return acc
  if q.isAppOf cWand && q.getAppNumArgs == 4 then
    return ← stripStages q.appArg! (prem.push q.appFn!.appArg!) acc (fuel - 1) unfold
  if q.isAppOf cForall && q.getAppNumArgs == 4 then
    let x ← mkFreshExprMVar q.appFn!.appArg!
    return ← stripStages (q.appArg!.beta #[x]) prem (acc.pop) (fuel - 1) unfold
  -- a definition that stands for a wand or ∀ (a triple, an atomic specification)
  if unfold then
    if let some q' ← (try unfoldDefinition? q catch _ => pure none) then
      let q' := (← whnfCore q').consumeMData
      if (q'.isAppOf cWand || q'.isAppOf cForall) && q'.getAppNumArgs == 4 then
        return ← stripStages q' prem acc (fuel - 1) unfold
  return acc

/-- The entailments a lemma statement provides: (projection, left side, right side). -/
def entailParts (body : Expr) : Array (String × Option Expr × Expr) :=
  let b := body.consumeMData
  let args := b.getAppArgs
  if b.isAppOf cEntails && args.size == 4 then #[("", some args[2]!, args[3]!)]
  else if b.isAppOf cEmpValid && args.size == 3 then #[("", none, args[2]!)]
  else if b.isAppOf cBiEntails && args.size == 4 then
    #[(".mp", some args[2]!, args[3]!), (".mpr", some args[3]!, args[2]!)]
  else #[]

def specOf (keys : Array DiscrTree.Key) : Nat :=
  keys.foldl (fun n k => match k with | .star => n | .other => n | _ => n + 1) 0

/-- the project-specific constants of a proposition: not connectives, modalities, types or instances -/
def domainConsts (env : Environment) (isProj : Name → Bool) (e : Expr) : Array Name :=
  e.getUsedConstants.filter fun c =>
    isProj c && !(`Iris.BI.BIBase).isPrefixOf c && !(`Iris.BUpd).isPrefixOf c && !(`Iris.FUpd).isPrefixOf c &&
    !c.isInternalDetail &&
    match env.find? c with
    | some ci => !ci.type.getForallBody.isSort && !(isInstanceCore env c)
    | none => false

def projPred (env : Environment) : Name → Bool :=
  let mods := env.header.moduleNames
  fun c => match env.getModuleIdxFor? c with
    | some i => let m := mods[i.toNat]!; (`Iris).isPrefixOf m || (`IrisITree).isPrefixOf m
    | none => true

/-- Discrimination tree of the conclusions of all project lemmas usable here. -/
def buildHintIndex : MetaM HintIndex := do
  let env ← getEnv
  let mods := env.header.moduleNames
  let isProj := projPred env
  -- (imported theorems of a `module` file are axioms here; the statement decides)
  let isEnt (ty : Expr) : Bool :=
    match ty.getForallBody.getAppFn.constName? with
    | some h => h == cEntails || h == cEmpValid || h == cBiEntails
    | none => false
  let cands : Array (Name × Expr) := env.constants.fold (init := #[]) fun acc c ci =>
    match ci with
    | .ctorInfo _ | .recInfo _ | .inductInfo _ | .quotInfo _ => acc
    | _ => if isEnt ci.type && !c.isInternalDetail && isProj c && !(`Iris.ProofMode).isPrefixOf c then
        acc.push (c, ci.type) else acc
  let mut tree : DiscrTree LemEntry := {}
  let mut byRoot : Std.HashMap Name (Array LemEntry) := {}
  let mut n := 0
  for (c, ty) in cands do
    let sv ← Meta.saveState
    let entries ← (do
        let (_, _, body) ← forallMetaTelescope ty
        let mut out : Array (Array DiscrTree.Key × LemEntry) := #[]
        for (proj, _, rhs) in entailParts body do
          let stages ← stripStages rhs #[]
          let concl ← instantiateMVars stages.back!.1
          let keys ← DiscrTree.mkPath concl
          match keys[0]? with
          | some .star | some .other | none => pure ()
          | _ => out := out.push (keys, { name := c, proj, spec := specOf keys, consts := domainConsts env isProj concl })
          -- the conclusion below its leading modalities (`|==> P`: a way to get `P` where the goal allows)
          let mut core := concl
          let mut ms : List String := []
          for _ in [0:4] do
            match modalityName? core with
            | some m => ms := ms ++ [m]; core := (← instantiateMVars core.appArg!).consumeMData
            | none => break
          if !ms.isEmpty then
            let keys ← DiscrTree.mkPath core
            match keys[0]? with
            | some .star | some .other | none => pure ()
            | _ =>
              let ent : LemEntry := { name := c, proj := proj, spec := specOf keys, consts := domainConsts env isProj core, mods := ", ".intercalate ms }
              out := out.push (keys, ent)
        pure out) <|> pure #[]
    sv.restore
    for (keys, e) in entries do
      tree := tree.insertKeyValue keys e
      match keys[0]? with
      | some (DiscrTree.Key.const r _) => if e.mods.isEmpty then byRoot := byRoot.insert r ((byRoot.getD r #[]).push e)
      | _ => pure ()
      n := n + 1
  if let some f ← IO.getEnv "IPX_HINTDBG" then
    let h ← IO.FS.Handle.mk f .append
    h.putStrLn s!"[index] {cands.size} project theorems, {n} entries, modules {mods.size}"
  return { tree, byRoot }

def getHintIndex : EngM HintIndex := do
  if let some t ← hintIndex.get then return t
  let t ← timed "hint.index" (do
    let t ← (buildHintIndex : MetaM HintIndex)
    pure t)
  hintIndex.set (some t)
  return t

/-- the conclusion of the main goal (proof mode or plain entailment) -/
def goalConcl? : EngM (Option (MVarId × Expr)) := do
  let some g := (← Tactic.getUnsolvedGoals).head? | return none
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let args := t.getAppArgs
  if t.isAppOf cEntails' && args.size == 4 then return some (g, args[3]!.consumeMData)
  if t.isAppOf cEntails && args.size == 4 then return some (g, args[3]!.consumeMData)
  if t.isAppOf cEmpValid && args.size == 3 then return some (g, args[2]!.consumeMData)
  return none

/-- names and propositions of the hypotheses in a proof-mode context -/
partial def hypTypesOf (e : Expr) (acc : Array (String × Expr)) : Array (String × Expr) :=
  match e with
  | .mdata d b =>
    match d.find `name with
    | some (.ofName n) =>
      let b := b.consumeMData
      acc.push (n.toString, if b.isAppOf cIrisHyp then b.appArg! else b)
    | _ => hypTypesOf b acc
  | .app f a => hypTypesOf a (hypTypesOf f acc)
  | _ => acc

def ppShort (e : Expr) (w : Nat := 160) : MetaM String := do
  let s := collapseWs ((← ppExpr (← instantiateMVars e)).pretty 200)
  return if s.length > w then (s.take w).toString ++ "…" else s

/-- `name (explicit binders) : statement` -/
def lemSig (c : Name) (maxLen : Nat := 280) : EngM String := do
  let some ci := (← getEnv).find? c | return c.toString
  let nm ← try (do
      let f ← PrettyPrinter.ppSignature c
      let w := (((f.fmt.pretty 400).splitOn " ")[0]!.splitOn ".{")[0]!
      pure w) catch _ => pure c.toString
  let sig ← try (forallTelescope ci.type fun xs b => do
      let mut bs : Array String := #[]
      for x in xs do
        let d ← x.fvarId!.getDecl
        if d.binderInfo.isExplicit then bs := bs.push s!" ({d.userName} : {← ppShort d.type 70})"
      return "".intercalate bs.toList ++ " : " ++ (← ppShort b 240)) catch _ => pure ""
  let sig := nm ++ sig
  return if sig.length > maxLen then (sig.take maxLen).toString ++ "…" else sig

structure Sugg where
  e : LemEntry
  /-- the tactic that accepts it ("" = not applicable as it stands) -/
  tac : String
  /-- the failing step applies after it -/
  bridge : Bool := false

/-- Library lemmas that apply to the main goal, most specific first. Candidates: the lemmas whose conclusion
matches the goal and covers at least half of its specific symbols (or after which the step `thenStep`
applies); the lemmas that conclude the goal under a modality; and, where the goal's tactic language applies
lemmas inside an evaluation context (`wp_apply`), the lemmas with the goal's head symbol all of whose
specific constants occur in the goal. -/
def matchingLemmas (thenStep : Option String) (skip : String → Bool) (maxTry : Nat := 40) (maxOut : Nat := 4)
    (budgetMs : Nat := 700) : EngM (Array Sugg) := do
  let some (g, concl) ← goalConcl? | return #[]
  let idx ← getHintIndex
  let env ← getEnv
  let gconsts := domainConsts env (projPred env) concl
  let cover (e : LemEntry) : Bool := 2 * e.consts.size ≥ gconsts.size
  let cands ← g.withContext (idx.tree.getMatch concl)
  -- (aliases of the same lemma: the plain name first)
  let rank (e : LemEntry) : Nat :=
    1000 * e.consts.size + 10 * e.spec + (if (`Rocq).isPrefixOf e.name then 0 else 1)
  let cands := (cands.filter (!·.consts.isEmpty)).qsort fun a b => rank a > rank b
  if let some f ← IO.getEnv "IPX_HINTDBG" then
    let h ← IO.FS.Handle.mk f .append
    h.putStrLn s!"[hint] goal {(← g.withContext (ppExpr concl)).pretty 200}: {cands.size} candidates, goal consts {gconsts}; top: {cands.toList.take 8 |>.map (fun e => s!"{e.name}{e.proj}/{e.consts.size}/{e.spec}/{e.mods}")}"
  let t0 ← IO.monoMsNow
  let mut out : Array Sugg := #[]
  let mut seen : Std.HashSet Name := {}
  let mut seenTy : Std.HashSet UInt64 := {}
  let mut tried := 0
  let tryOne (tac : String) (e : LemEntry) : EngM (Option Sugg) := do
    let sv ← Tactic.saveState
    let r ← if ← tryText s!"{tac} {e.name}{e.proj}" 1500 then
        let bridge ← match thenStep with
          | some st => tryText st 3000
          | none => pure false
        pure (some { e, tac, bridge : Sugg })
      else pure none
    sv.restore (restoreInfo := false)
    return r
  for e in cands do
    if tried ≥ maxTry || out.size ≥ maxOut + 4 || (← IO.monoMsNow) > t0 + budgetMs then break
    if seen.contains e.name || skip e.name.toString then continue
    seen := seen.insert e.name
    let th := match env.find? e.name with | some ci => hash ci.type | none => 0
    if seenTy.contains th then continue
    seenTy := seenTy.insert th
    if !e.mods.isEmpty then
      -- gives the goal under a modality: usable where the goal can absorb that modality
      if cover e then
        let sv ← Tactic.saveState
        let ok ← tryText s!"imod {e.name}{e.proj} with _hint_h\niexact _hint_h" 1500
        sv.restore (restoreInfo := false)
        out := out.push { e, tac := if ok then "imod" else "" }
      continue
    tried := tried + 1
    if let some r ← tryOne "iapply" e then
      if r.bridge || cover e then out := out.push r
  -- lemmas about a subterm of the goal (a program step inside an evaluation context)
  let cfg ← read
  if out.size < maxOut && (parseSeq cfg.pmctx "wp_apply x").toOption.isSome then
    if let .const root _ := concl.getAppFn then
      let gc : Std.HashSet Name := Std.HashSet.ofArray concl.getUsedConstants
      let sub := ((idx.byRoot.getD root #[]).filter fun e =>
        e.proj.isEmpty && e.consts.size ≥ 2 && e.consts.all gc.contains).qsort fun a b => rank a > rank b
      for e in sub do
        if tried ≥ maxTry || out.size ≥ maxOut + 4 || (← IO.monoMsNow) > t0 + budgetMs then break
        if seen.contains e.name || skip e.name.toString then continue
        seen := seen.insert e.name
        let th := match env.find? e.name with | some ci => hash ci.type | none => 0
        if seenTy.contains th then continue
        seenTy := seenTy.insert th
        tried := tried + 1
        if let some r ← tryOne "wp_apply" e then out := out.push { r with bridge := false }
  -- lemmas after which the step applies first
  let sorted := (out.filter (·.bridge)) ++ (out.filter (!·.bridge))
  return sorted.extract 0 maxOut

def suggText (found : Array Sugg) : EngM String := do
  if found.isEmpty then return ""
  let mut ls : Array String := #[]
  for sg in found do
    let e := sg.e
    let nm := s!"{e.name}{e.proj}"
    let how :=
      if !e.mods.isEmpty then
        (if sg.tac == "imod" then s!"  [`imod {nm} with H` gives the goal as `H`]"
         else s!"  [concludes the goal under a modality ({e.mods}): `imod {nm} with H` where the goal has an update modality]")
      else if sg.bridge then s!"  [after `{sg.tac} {nm}` this step applies]"
      else if e.proj.isEmpty && sg.tac == "iapply" then "" else s!"  [`{sg.tac} {nm}`]"
    ls := ls.push s!"  {← lemSig e.name}{how}"
  return "lemmas that apply to this goal:\n" ++ "\n".intercalate ls.toList

/-- unification as the proof mode's instances do it: without unfolding definitions -/
def deq (a b : Expr) : MetaM Bool := do
  try withCurrHeartbeats <| withTheReader Core.Context (fun c => { c with maxHeartbeats := 300 * 1000 }) <|
    withTransparency .instances <| isDefEq a b
  catch _ => pure false

/-- … and with definitions unfolded -/
def deqUnfold (a b : Expr) : MetaM Bool := do
  try withCurrHeartbeats <| withTheReader Core.Context (fun c => { c with maxHeartbeats := 300 * 1000 }) <| isDefEq a b
  catch _ => pure false

/-- a note when two different-looking terms are equal by definition: the definition to unfold -/
def unfoldNote (a b : Expr) : MetaM (String × List Name) := do
  let sv ← Meta.saveState
  let eq ← deqUnfold a b
  sv.restore
  unless eq do return ("", [])
  let defOf (e : Expr) : MetaM (Option Name) := do
    match e.getAppFn with
    | .const n _ => if (← (try unfoldDefinition? e catch _ => pure none)).isSome then pure (some n) else pure none
    | _ => pure none
  let ds := ((← defOf a).toList ++ (← defOf b).toList).eraseDups
  let which := if ds.isEmpty then "" else s!" (`iunfold {" ".intercalate (ds.map toString)}`, or `… at H` for a hypothesis)"
  return (s!" — these are equal by definition, but the proof mode does not unfold definitions when it matches{which}", ds)

structure Diff where
  left : String
  right : String
  /-- enclosing connectives -/
  path : List String
  /-- set when the two are equal by definition -/
  note : String
  /-- … and the definitions to unfold for that -/
  defs : List Name := []

/-- Where two propositions first differ; `none` when they unify. -/
partial def firstDiff (a b : Expr) (path : List String) (fuel : Nat := 12) : MetaM (Option Diff) := do
  if ← deq a b then return none
  let a := (← instantiateMVars a).consumeMData.headBeta
  let b := (← instantiateMVars b).consumeMData.headBeta
  let leaf : MetaM (Option Diff) := do
    let (note, defs) ← unfoldNote a b
    return some ⟨← ppShort a, ← ppShort b, path, note, defs⟩
  if fuel == 0 then return ← leaf
  match a, b with
  | .lam n d ba bi, .lam _ d' bb _ =>
    if !(← deq d d') then return ← leaf
    withLocalDecl n bi d fun x => firstDiff (ba.instantiate1 x) (bb.instantiate1 x) path (fuel - 1)
  | _, _ =>
    let fa := a.getAppFn
    let fb := b.getAppFn
    if fa.isConst && fb.isConst && fa.constName! == fb.constName! && a.getAppNumArgs == b.getAppNumArgs
        && a.getAppNumArgs > 0 then
      let as := a.getAppArgs
      let bs := b.getAppArgs
      let info ← getFunInfoNArgs fa as.size
      let nm := (fa.constName!.components.getLast?.map toString).getD ""
      for i in [0:as.size] do
        unless ← deq as[i]! bs[i]! do
          -- an implicit argument (a type, an instance) differs: show the terms themselves
          if !((info.paramInfo[i]?.map (·.isExplicit)).getD true) then return ← leaf
          return ← firstDiff as[i]! bs[i]! (path ++ [nm]) (fuel - 1)
      return ← leaf
    return ← leaf

def diffText (what whatB : String) (d : Diff) : String :=
  let inside := if d.path.isEmpty then "" else s!" (inside `{" › ".intercalate d.path}`)"
  s!"first difference{inside}: {what} has `{d.left}`, {whatB} has `{d.right}`{d.note}"

/-- split at spaces outside brackets -/
def topTokens (s : String) : Array String := Id.run do
  let mut out : Array String := #[]
  let mut cur := ""
  let mut depth := 0
  for c in s.toList do
    if isOpenB c then depth := depth + 1
    if isCloseB c then depth := depth - 1
    if (c == ' ' || c == '\n') && depth == 0 then
      if !cur.isEmpty then out := out.push cur
      cur := ""
    else cur := cur.push c
  if !cur.isEmpty then out := out.push cur
  return out

structure ApplyParts where
  kw : String
  term : String
  res : Array String
  /-- the step adds the conclusion to the context (no goal to match) -/
  forward : Bool

/-- lemma and resources of an apply-like step -/
def parseApply (src : String) : Option ApplyParts := Id.run do
  if src.contains '\n' then return none
  let kw := firstWord src
  let rest := (src.drop kw.length).toString.trimAscii.toString
  let cutLast (s sep : String) : String :=
    let ps := s.splitOn sep
    if ps.length > 1 then sep.intercalate ps.dropLast else s
  if ["iapply", "wp_apply", "iexact", "twp_apply"].contains kw then
    let ps := rest.splitOn " $$ "
    return some ⟨kw, ps[0]!.trimAscii.toString, topTokens (cutLast (ps.getD 1 "") " with "), false⟩
  if kw == "use" || kw == "get" then
    let body := cutLast rest " as "
    let ps := body.splitOn " : "
    return some ⟨kw, ps[0]!.trimAscii.toString, topTokens (" : ".intercalate ps.tail!), kw == "get"⟩
  if ["icases", "imod", "ispecialize"].contains kw then
    let body := cutLast rest " with "
    let ps := body.splitOn " $$ "
    if ps.length < 2 then return none
    return some ⟨kw, ps[0]!.trimAscii.toString, topTokens ps[1]!, true⟩
  if kw == "ihave" then
    let ps := rest.splitOn " := "
    if ps.length != 2 then return none
    let qs := ps[1]!.splitOn " $$ "
    if qs.length < 2 then return none
    return some ⟨kw, qs[0]!.trimAscii.toString, topTokens qs[1]!, true⟩
  return none

def peelMods (e : Expr) : MetaM (Expr × List String) := do
  let mut e := (← instantiateMVars e).consumeMData
  let mut ms : List String := []
  for _ in [0:8] do
    match modalityName? e with
    | some m => ms := ms ++ [m]; e := (← instantiateMVars e.appArg!).consumeMData
    | none => break
  return (e, ms)

/-- The explanation of a failing apply step (`explain`) and the lemmas that fit instead (`suggest`). -/
def applyHints (src : String) (err : StepErr) : EngM (String × Array String) := do
  let cfg ← read
  unless cfg.suggest || cfg.explain do return ("", #[])
  let some g := (← Tactic.getUnsolvedGoals).head? | return ("", #[])
  let some ap := parseApply src |
    -- any other failing step: the lemmas that apply to the goal it was run on
    if cfg.suggestAll then
      let sv ← Tactic.saveState
      let found ← try timed "hint.search" (matchingLemmas none (fun _ => false)) catch _ => pure #[]
      sv.restore (restoreInfo := false)
      return (← suggText found, #[])
    return ("", #[])
  let has (k : String) : Bool := (err.msg.splitOn k).length > 1
  let unknown := has "Unknown identifier" || has "Unknown constant"
  let premErr := has "IntoWand"
  let conclErr := has "cannot apply" || has "cannot unify" || has "could not unify" || has "not an entailment"
  unless unknown || premErr || conclErr || cfg.suggestAll do return ("", #[])
  -- (`wp_apply` matches the lemma against a subterm of the goal: nothing to compare the conclusion with)
  let inCtx := ap.kw == "wp_apply" || ap.kw == "twp_apply"
  let sv ← Tactic.saveState
  let mut out : Array String := #[]
  let mut fixes : Array String := #[]
  -- does the conclusion of the lemma fit the goal? (`none`: not known)
  let mut conclFits : Option Bool := none
  if !unknown then
    try
      let r ← g.withContext do
        let gt := (← instantiateMVars (← g.getType)).consumeMData
        let hyps := if gt.isAppOf cEntails' && gt.getAppNumArgs == 4 then hypTypesOf (gt.getArg! 2) #[] else #[]
        -- the statement of the lemma: a hypothesis of the context, or a term
        let stmt? : Option (Option Expr × Expr) ← (do
          if let some (_, ty) := hyps.find? (·.1 == ap.term) then return some (none, ty)
          let .ok stx := Parser.runParserCategory (← getEnv) `term ap.term | return none
          let e ← try Term.withoutErrToSorry (Tactic.elabTerm stx none (mayPostpone := true)) catch _ => return none
          let (_, _, body) ← forallMetaTelescope (← instantiateMVars (← inferType e))
          let some (_, lhs?, rhs) := (entailParts (← instantiateMVars body))[0]? | return none
          return some (lhs?, rhs))
        let some (lhs?, rhs) := stmt? | return (none, #[], #[])
        let stages ← stripStages rhs (match lhs? with | some l => #[l] | none => #[]) (unfold := true)
        let mut msgs : Array String := #[]
        let mut fx : Array String := #[]
        let mut fits : Option Bool := none
        let mut prems : Array Expr := stages.back!.2
        if !ap.forward && !inCtx then
          let some (_, goal) ← goalConcl? | return (none, #[], #[])
          let mut hit := false
          for (c, ps) in stages do
            if !hit then
              if ← deq c goal then
                hit := true
                prems := ps
          fits := some hit
          -- (when the tactic itself complains about a premise, it got past the conclusion)
          if !hit && cfg.explain && conclErr && !premErr then
            let concl := stages.back!.1
            let (goalCore, gm) ← peelMods goal
            let (conclCore, cm) ← peelMods concl
            if !gm.isEmpty && cm.isEmpty && (← deq concl goalCore) then
              msgs := msgs.push s!"`{ap.term}` fits the goal below its leading modality ({", ".intercalate gm}): remove that first (`imodintro`, `inext`), or apply a lemma that concludes under it"
            else if !cm.isEmpty && gm.isEmpty && (← deq conclCore goal) then
              msgs := msgs.push s!"`{ap.term}` concludes under a modality ({", ".intercalate cm}) that the goal does not have: `imod {ap.term} … with H` gives its conclusion as a hypothesis when the goal can absorb the modality"
            else
              let cs ← ppShort concl 200
              match ← firstDiff concl goal [] with
              | some d =>
                fx := fx ++ (d.defs.map fun n => s!"iunfold {n}").toArray
                -- (two different statements as a whole: the error message shows them already)
                if !d.path.isEmpty || !d.note.isEmpty then
                  let top := if d.path.isEmpty then s!"`{ap.term}` concludes `{cs}`, which is not the form of the goal{d.note}" else
                    s!"`{ap.term}` concludes `{cs}`; against the goal, {diffText "the lemma" "the goal" d}"
                  msgs := msgs.push top
              | none => pure ()
        -- premises against the hypotheses given for them
        if cfg.explain && premErr && fits != some false then
          let toks := ap.res.filter fun t => !t.startsWith "%"
          for i in [0:toks.size] do
            let tk := toks[i]!
            let nm := if tk.startsWith "#" then (tk.drop 1).toString else tk
            let some (_, hty) := hyps.find? (·.1 == nm) | continue
            let some p := prems[i]? |
              msgs := msgs.push s!"`{ap.term}` has {prems.size} premise(s); there is none for `{tk}`"
              break
            let (pCore, pm) ← peelMods p
            let (hCore, hm) ← peelMods hty
            let svM ← Meta.saveState
            if ← deq pCore hCore then
              if pm.isEmpty && !(hm.filter (fun m => m != "intuitionistically" && m != "persistently")).isEmpty then
                msgs := msgs.push s!"`{nm}` is under a modality ({", ".intercalate hm}) that the premise `{← ppShort p 120}` does not have: eliminate it first (`imod {nm}`)"
              continue
            svM.restore
            -- does it fit another premise?
            let mut other : Option Nat := none
            for j in [0:prems.size] do
              if j != i && other.isNone then
                let s2 ← Meta.saveState
                if ← deq (← peelMods prems[j]!).1 hCore then other := some j
                s2.restore
            let whereTo := match other with
              | some j => s!" (it fits premise {j + 1}; the resources are given in the order of the premises)"
              | none => ""
            let sepNote := if pCore.isAppOf `Iris.BI.BIBase.sep && !hCore.isAppOf `Iris.BI.BIBase.sep then
              " (this premise is a `∗` of several parts: give the hypotheses for it as one group `[H1 H2]`)" else ""
            match ← firstDiff pCore hCore [] with
            | some d =>
              fx := fx ++ (d.defs.map fun n => s!"iunfold {n} at {nm}").toArray
              msgs := msgs.push s!"`{nm}` does not fit premise {i + 1} of `{ap.term}`, `{← ppShort p 160}`{whereTo}{sepNote}; {diffText "the premise" s!"`{nm}`" d}"
            | none => pure ()
            break
        return (fits, msgs, fx)
      conclFits := r.1
      out := out ++ r.2.1
      fixes := r.2.2
    catch _ => pure ()
    sv.restore (restoreInfo := false)
  -- lemmas that fit the goal, when this one does not (or does not exist)
  if cfg.suggest && !ap.forward && !premErr && (unknown || conclFits == some false || cfg.suggestAll) then
    let bare := ((ap.term.splitOn " ")[0]!.replace "(" "")
    let found ← try timed "hint.search" (matchingLemmas (some src) (fun n => n == bare || n.endsWith ("." ++ bare)))
      catch e => do
        if (← IO.getEnv "IPX_HINTDBG").isSome then out := out.push s!"(suggest failed: {← e.toMessageData.toString})"
        pure #[]
    sv.restore (restoreInfo := false)
    let t ← suggText found
    if !t.isEmpty then out := out.push t
  return ("\n".intercalate out.toList, fixes)

mutual
partial def runSeq (seq : Syntax) (finish : EngM Bool := pure true) : EngM Bool :=
  runFrom (seqItems seq) 0 finish

/-- Run the block `inner` on goal `g` alone, step by step; what it leaves open is reported and admitted. -/
partial def runBlock (g : MVarId) (inner : Syntax) : EngM Unit := do
  let cfg ← read
  Tactic.setGoals [g]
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

/-- Flow mode: step into the branches of `case t x => …`, `next x => …` and `induction/cases … with | c x => …`
(so that flow steps, repairs and reports work inside them). False: run the step as a whole. -/
partial def stepInto (t : Syntax) : EngM Bool := do
  let cfg ← read
  let (a, b) := stxRange t
  let k := t.getKind
  if k == ``Lean.Parser.Tactic.case || (firstWord (sub cfg.script a b)) == "next" then
    let some inner := findKind? ``Parser.Tactic.tacticSeq t | return false
    let (ia, _) := stxRange inner
    let head := (sub cfg.script a ia).trimAscii.toString
    unless head.endsWith "=>" do return false
    let head := (head.dropEnd 2).toString.trimAscii.toString
    if head.contains '|' then return false
    let args := if head.startsWith "case" then (head.drop 4).toString else "_" ++ (head.drop 4).toString
    let sv ← Tactic.saveState
    unless ← tryText s!"case' {args} => skip" do
      sv.restore (restoreInfo := false)
      return false
    let gs ← Tactic.getUnsolvedGoals
    let some g := gs.head? | return false
    runBlock g inner
    Tactic.setGoals gs.tail!
    return true
  if k == ``Lean.Parser.Tactic.induction || k == ``Lean.Parser.Tactic.cases || k == `Iris.ProofMode.iinduction
      || (firstWord (sub cfg.script a b)) == "iinduction" then
    let rec alts (stx : Syntax) (acc : Array Syntax) : Array Syntax :=
      if stx.getKind == ``Lean.Parser.Tactic.inductionAlt then acc.push stx else
      match stx with
      | .node _ _ args => args.foldl (fun acc c => alts c acc) acc
      | _ => acc
    let as := alts t #[]
    flog s!"stepInto {k} alts={as.size}"
    if as.isEmpty then return false
    -- every branch: one constructor name, a tactic block
    let mut info : Array (String × Syntax) := #[]
    for alt in as do
      let rhs := alt[alt.getNumArgs - 1]
      let some seq := findKind? ``Parser.Tactic.tacticSeq rhs | return false
      let (la, _) := stxRange alt
      let (ra, _) := stxRange seq
      let lhs := (sub cfg.script la ra).trimAscii.toString
      unless lhs.endsWith "=>" do return false
      let lhs := (lhs.dropEnd 2).toString.trimAscii.toString
      if ((lhs.splitOn "|").length != 2) then return false
      let name := (((lhs.drop 1).toString.trimAscii.toString.splitOn " ").headD "").replace "@" ""
      if name == "_" || name.isEmpty || name.endsWith "=>" then return false
      info := info.push (name, seq)
    -- the step with `?_` for every branch
    let mut text := ""
    let mut pos := a
    for (_, seq) in info do
      let (ra, rb) := stxRange seq
      text := text ++ sub cfg.script pos ra ++ "?_"
      pos := rb
    text := dedent (text ++ sub cfg.script pos b) (colOf cfg a)
    let sv ← Tactic.saveState
    let gs0 ← Tactic.getUnsolvedGoals
    if let some e ← tryTextErr text then
      flog s!"stepInto: holes failed: {e.msg.take 300}\n{text}"
      sv.restore (restoreInfo := false)
      return false
    let gs1 ← Tactic.getUnsolvedGoals
    let newGoals := gs1.filter fun g => !gs0.contains g
    let rest := gs1.filter fun g => gs0.contains g
    if newGoals.length != info.size then
      flog s!"stepInto: {newGoals.length} goals for {info.size} branches"
      sv.restore (restoreInfo := false)
      return false
    let mut pairs : Array (MVarId × Syntax) := #[]
    let mut left := newGoals
    for (name, seq) in info do
      let some g ← left.findM? (fun g => do
          let tag ← g.getTag
          return tag.eraseMacroScopes.toString.splitOn "." |>.getLast! |> (· == (name.splitOn ".").getLast!))
        | do flog s!"stepInto: no goal tagged {name}: {← newGoals.mapM (·.getTag)}"; sv.restore (restoreInfo := false); return false
      left := left.filter (· != g)
      pairs := pairs.push (g, seq)
    for (g, seq) in pairs do
      runBlock g seq
    Tactic.setGoals rest
    return true
  return false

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
    let nextKw := if h2 : i + 1 < items.size then
        let (na, nb) := stxRange items[i + 1]
        firstWord (sub cfg.script na nb)
      else ""
    let (ta, tb) := stxRange t
    let stepSrc := sub cfg.script ta tb
    if cfg.flow then discard <| goalHyps gs.head!
    let ok ← runStep t (i + 1 == items.size) nextKw
    if cfg.flow then
      if ok then
        trackGone gs.head! gs (lineOf cfg ta) ((stepSrc.takeWhile (· != '\n')).toString)
      else if (← get).fails.size > rsPre.fails.size then
        let note ← goneNote gs.head! stepSrc
        if !note.isEmpty then
          modify fun st => { st with fails := st.fails.modify (st.fails.size - 1) fun f =>
            if (f.msg.splitOn "is not in the context of this goal any more").length > 1 then f
            else { f with msg := f.msg ++ note } }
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

partial def runStep (t : Syntax) (isLast : Bool) (nextKw : String := "") : EngM Bool := do
  let cfg ← read
  let (a, b) := stxRange t
  if cfg.flow && (sub cfg.script a b).trimAscii.toString == "iframe" then
    -- the tool keeps persistent hypotheses in the intuitionistic context: `iframe` uses them as well
    let ok ← tryText "iframe ∗ #"
    if ok then
      addEditQ a b "iframe ∗ #"
      return true
  if cfg.flow then
    let into ← stepInto t
    if into then return true
  if t.getKind == `AiPM.flowUse || t.getKind == `AiPM.flowGet then
    timed "flow" (runFlow t (t.getKind == `AiPM.flowGet) nextKw)
  else if t.getKind == `AiPM.flowFlat then
    timed "flow" (runFlat t)
  else if t.getKind == ``cdot then
    let gs ← Tactic.getUnsolvedGoals
    runBlock gs.head! ((findKind? ``Parser.Tactic.tacticSeq t).getD t[1])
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
      let whole := dedent (sub cfg.script a b) (colOf cfg a)
      src := (src.takeWhile (· != '\n')).toString
      let lem ← try usedLemmaSigs src catch _ => pure ""
      -- (only for a step that failed itself: the state is the one before it)
      let (hint, fixes) ← if line == lineOf cfg a then (try timed "hints" (applyHints whole err) catch _ => pure ("", #[]))
        else pure ("", #[])
      -- a definition whose unfolding alone makes the lemma fit: unfold it (the explanation found which)
      if cfg.repair && !cfg.speculating then
        for fx in fixes do
          let src' := fx ++ "\n" ++ whole
          if ← tryText src' then
            addEdit a b (reindent src' (colOf cfg a)) s!"L{line}: inserted `{fx}` (the lemma fits only with this definition unfolded)"
            return true
      addFail line src err.msg state lem hint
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
  flow : Bool := false
  /-- "s": suggest lemmas that fit the goal, "e": explain mismatches -/
  hints : String := ""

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
    skipRepair := !noSkip, assumeHave := !noAssume, flow := rc.flow,
    suggest := rc.hints.contains 's', explain := rc.hints.contains 'e', suggestAll := rc.hints.contains 'a',
    noEnter := (← IO.getEnv "IPX_NOENTER").isSome,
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
          let (fa, fb) := stxRange items[0]!
          let _ := fb
          let sv0 ← Tactic.saveState
          let rs0 ← get
          let unsure ← IpX.timed "flow" (IpX.flowEnter fa (IpX.colOf cfg fa)
            (items.map fun it => let (x, y) := IpX.stxRange it; IpX.sub script x y))
          let fin : EngM Bool := do
            if (← Tactic.getUnsolvedGoals).isEmpty then return true
            timed "closersEnd" (tryClosers le (colOf cfg (stxRange items[0]!).1))
          let mut ok ← IpX.runSeq seq fin
          if unsure && (!ok || (← get).failed) then
            -- the script names no introduced hypothesis and fails: it may be written for the goal as
            -- stated — run it that way, and keep that run when it works
            let sv1 ← Tactic.saveState
            let rs1 ← get
            sv0.restore (restoreInfo := false)
            set rs0
            let ok2 ← withReader (fun c => { c with noEnter := true }) (IpX.runSeq seq fin)
            if ok2 && !(← get).failed then ok := ok2
            else
              sv1.restore (restoreInfo := false)
              set rs1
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
        rs := { rs with fails := rs.fails.push ⟨0, "(whole script)", why, "", "", ""⟩ }
      return (good, rs, r.2.2)
    termAct.run' { declName? := some declName }
  try
    let (good, rs, openSt) ← ctx.runMetaM {} act
    pure (good, applyEdits script rs.edits, rs.notes, rs.fails, openSt)
  catch e =>
    pure (false, script, #[], #[⟨0, "", s!"engine error: {e}", "", "", ""⟩], "")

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
      return (false, script, #[], pre.push ⟨line, src, "syntax error:" ++ msg, "", "", ""⟩, "")
    return (false, script, #[], #[⟨line, src, "syntax error:" ++ msg, state, "", ""⟩], "")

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
  let flow := (req.getObjValAs? Bool "flow").toOption.getD false
  let hints := (req.getObjValAs? String "hints").toOption.getD ((← IO.getEnv "IPX_HINTS").getD "")
  let rcBase : ReqCfg := { allowSorry, envPre := cst.env, closers, preps, alts, aliases, nameIndex := {}, tokIndex := {}, maxRepairs, repair, searchHb, flow, hints }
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
            fails := fails.push (Json.mkObj [("line", f.line), ("src", f.src), ("msg", f.msg), ("state", f.state), ("lemmas", f.lemmas), ("hint", f.hint), ("hole", hi)])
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
              flow := (rq.getObjValAs? Bool "flow").toOption.getD rc0.flow
              hints := (rq.getObjValAs? String "hints").toOption.getD rc0.hints
              closers := (rq.getObjValAs? (Array String) "closers").toOption.getD rc0.closers
              maxRepairs := (rq.getObjValAs? Nat "maxRepairs").toOption.getD rc0.maxRepairs }
            pure (header (← process cs rc))
          catch e => pure (Json.mkObj [("error", toString e)])
        IO.FS.writeFile (path ++ ".res.tmp") res.compress
        IO.FS.rename (path ++ ".res.tmp") (path ++ ".res")
    return 0
