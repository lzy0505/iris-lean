import Lean
/-!
`ipcheck`: elaborate a file prefix once, then try several candidate continuations from the same
state. For every candidate report messages and the tactic state in front of each failing tactic.

usage: ipcheck request.json   (prints one JSON object)
request: {"file": str, "module": str, "prefix": str, "candidates": [str], "opts": {..}}
-/
open Lean Elab Frontend Meta

structure CandResult where
  msgs : Array Json := #[]
  states : Array Json := #[]
  ok : Bool := true

/-- Collect all tactic info nodes (with context) of a tree. -/
partial def collectTacticInfos (t : InfoTree) (ctx? : Option ContextInfo)
    (acc : Array (ContextInfo × TacticInfo)) : Array (ContextInfo × TacticInfo) :=
  match t with
  | .context pc t => collectTacticInfos t (pc.mergeIntoOuter? ctx?) acc
  | .node i cs =>
    let acc := match i, ctx? with
      | .ofTacticInfo ti, some ctx => acc.push (ctx, ti)
      | _, _ => acc
    cs.foldl (fun acc c => collectTacticInfos c ctx? acc) acc
  | .hole _ => acc

def ppGoalsBefore (ctx : ContextInfo) (ti : TacticInfo) : IO String := do
  let ctx := { ctx with mctx := ti.mctxBefore }
  let fmt ← ctx.runMetaM {} do
    let gs := ti.goalsBefore
    if gs.isEmpty then return f!"no goals"
    let fs ← gs.mapM fun g => Meta.ppGoal g
    return Format.joinSep fs (Format.line ++ Format.line)
  return (fmt.pretty 110)

def ppGoalsAfter (ctx : ContextInfo) (ti : TacticInfo) : IO String := do
  let ctx := { ctx with mctx := ti.mctxAfter }
  let fmt ← ctx.runMetaM {} do
    let gs := ti.goalsAfter
    if gs.isEmpty then return f!"no goals"
    let fs ← gs.mapM fun g => Meta.ppGoal g
    return Format.joinSep fs (Format.line ++ Format.line)
  return (fmt.pretty 110)

/-- Is `stx` an "atomic step" position: canonical source range. -/
def stxRange? (stx : Syntax) : Option (String.Pos.Raw × String.Pos.Raw) := do
  let s ← stx.getPos? (canonicalOnly := true)
  let e ← stx.getTailPos? (canonicalOnly := true)
  return (s, e)

def isSeqKind (k : SyntaxNodeKind) : Bool :=
  k == ``Parser.Tactic.tacticSeq || k == ``Parser.Tactic.tacticSeq1Indented ||
  k == ``Parser.Tactic.tacticSeqBracketed || k == ``Parser.Term.byTactic || k == nullKind ||
  k == ``Parser.Tactic.paren || k == ``cdot || k == ``cdotTk

/-- Find the innermost source-level tactic step containing `pos`. -/
def findStep (infos : Array (ContextInfo × TacticInfo)) (pos : String.Pos.Raw) :
    Option (ContextInfo × TacticInfo) := Id.run do
  let mut best : Option (ContextInfo × TacticInfo × String.Pos.Raw × String.Pos.Raw) := none
  for (ctx, ti) in infos do
    if isSeqKind ti.stx.getKind then continue
    let some (s, e) := stxRange? ti.stx | continue
    unless s ≤ pos && pos ≤ e do continue
    match best with
    | none => best := some (ctx, ti, s, e)
    | some (_, _, bs, be) =>
      -- prefer later start; on ties prefer the wider one (the user-written tactic)
      if s > bs || (s == bs && e > be) then best := some (ctx, ti, s, e)
  return best.map fun (c, t, _, _) => (c, t)

def runCandidate (file : String) (pfx cand : String) (st0 : Command.State) (wantState : Bool) :
    IO CandResult := do
  let input := pfx ++ cand
  let inputCtx := Parser.mkInputContext input file
  let startPos : String.Pos.Raw := ⟨pfx.utf8ByteSize⟩
  let mut pstate : Parser.ModuleParserState := { pos := startPos, recovering := false }
  let mut cst := { st0 with infoState := { enabled := true }, messages := {} }
  let mut res : CandResult := {}
  let mut done := false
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
      cst := c
      msgs := msgs ++ c.messages
    | .error e =>
      let txt ← e.toMessageData.toString
      res := { res with
        ok := false
        msgs := res.msgs.push (Json.mkObj [("sev", "error"), ("line", 0), ("col", 0),
          ("text", s!"internal: {txt}")]) }
    let infos := cst.infoState.trees.foldl (fun acc t => collectTacticInfos t none acc) #[]
    let mut nstate := 0
    for m in msgs.toList do
      let text ← m.data.toString
      let sev := match m.severity with
        | .error => "error" | .warning => "warning" | .information => "info"
      if m.severity == .error then res := { res with ok := false }
      if m.severity == .warning && (text.splitOn "sorry").length > 1 then
        res := { res with ok := false }
      let endPos := m.endPos.getD m.pos
      res := { res with msgs := res.msgs.push (Json.mkObj [("sev", sev), ("line", m.pos.line),
        ("col", m.pos.column), ("eline", endPos.line), ("ecol", endPos.column), ("text", text)]) }
      if m.severity == .error && wantState && nstate < 2 then
        let p := inputCtx.fileMap.ofPosition m.pos
        if let some (ctx, ti) := findStep infos p then
          nstate := nstate + 1
          let s ← try ppGoalsBefore ctx ti catch _ => pure "<state unavailable>"
          let tp := inputCtx.fileMap.toPosition (ti.stx.getPos?.getD p)
          res := { res with states := res.states.push (Json.mkObj [("line", tp.line),
            ("col", tp.column), ("eline", m.pos.line), ("state", s)]) }
    done := Parser.isTerminalCommand cmd
  return res

unsafe def main (args : List String) : IO UInt32 := do
  let [reqFile] := args | do IO.eprintln "usage: ipcheck request.json"; return 1
  let req ← IO.ofExcept (Json.parse (← IO.FS.readFile reqFile))
  let file ← IO.ofExcept (req.getObjValAs? String "file")
  let modStr ← IO.ofExcept (req.getObjValAs? String "module")
  let pfx ← IO.ofExcept (req.getObjValAs? String "prefix")
  let cands ← IO.ofExcept (req.getObjValAs? (Array String) "candidates")
  let wantState := (req.getObjValAs? Bool "states").toOption.getD true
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
  let cmdState := Command.mkState env {} opts
  -- process the prefix
  let mut pstate := parserState
  let mut cst := cmdState
  let mut done := false
  let mut prefixErrs : Array Json := #[]
  let tp0 ← IO.monoMsNow
  while !done do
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
          prefixErrs := prefixErrs.push (Json.mkObj [("line", m.pos.line),
            ("text", (← m.data.toString))])
    | .error e => prefixErrs := prefixErrs.push (Json.mkObj [("line", 0),
        ("text", s!"internal: {← e.toMessageData.toString}")])
  let tp1 ← IO.monoMsNow
  let mut out : Array Json := #[]
  for c in cands do
    let t0 ← IO.monoMsNow
    let r ← runCandidate file pfx c cst wantState
    let t1 ← IO.monoMsNow
    out := out.push (Json.mkObj [("ok", r.ok), ("msgs", Json.arr r.msgs),
      ("states", Json.arr r.states), ("ms", t1 - t0)])
  IO.println (Json.mkObj [("headerErrors", toJson hdrErrs), ("prefixErrors", Json.arr prefixErrs), ("prefixMs", tp1 - tp0),
    ("results", Json.arr out)]).compress
  return 0
