import Lean
/-!
Extract, for one source file, every command together with the outermost `by` blocks in it that use
at least one tactic whose syntax kind lives in an `Iris*` namespace.

usage: lake env lean --run Extract.lean <file.lean> <Module.Name>
Prints one JSON object per line (one per command that has such `by` blocks).
-/
open Lean Elab Frontend

partial def collectIrisTactics (tacKinds : Std.HashSet Name) (stx : Syntax) (acc : Array Name) :
    Array Name := Id.run do
  let mut acc := acc
  if let .node _ k args := stx then
    let r := k.getRoot
    if r == `Iris || r == `IrisITree then acc := acc.push k
    for a in args do acc := collectIrisTactics tacKinds a acc
  return acc

/-- outermost `by` blocks that contain an Iris tactic -/
partial def collectBy (tacKinds : Std.HashSet Name) (stx : Syntax)
    (acc : Array (Syntax × Array Name)) : Array (Syntax × Array Name) := Id.run do
  let mut acc := acc
  if let .node _ k args := stx then
    if k == ``Parser.Term.byTactic then
      let ks := collectIrisTactics tacKinds stx #[]
      if !ks.isEmpty then return acc.push (stx, ks)
      return acc
    for a in args do acc := collectBy tacKinds a acc
  return acc

partial def findDeclId (stx : Syntax) : Option Name :=
  match stx with
  | .node _ k args =>
    if k == ``Parser.Command.declId then some args[0]!.getId
    else args.findSome? findDeclId
  | _ => none

partial def firstAtoms (stx : Syntax) (n : Nat) : List String :=
  (go stx #[]).toList.take n
where go (stx : Syntax) (acc : Array String) : Array String :=
  if acc.size ≥ 8 then acc else
  match stx with
  | .atom _ v => acc.push v
  | .node _ _ args => args.foldl (fun acc a => go a acc) acc
  | _ => acc

def declKind (stx : Syntax) : String := Id.run do
  -- declaration := declModifiers (theorem|def|instance|example|...)
  if stx.getKind == ``Parser.Command.declaration then
    return (stx[1].getKind.toString.splitOn ".").getLast!
  return (stx.getKind.toString.splitOn ".").getLast!

unsafe def main (args : List String) : IO UInt32 := do
  let [file, modStr, setupFile] := args | do IO.eprintln "usage: Extract file module setup.json"; return 1
  let setup ← ModuleSetup.load setupFile
  let input ← IO.FS.readFile file
  initSearchPath (← findSysroot)
  unsafe enableInitializersExecution
  let inputCtx := Parser.mkInputContext input file
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let opts := setup.options.toOptions
  let header : HeaderSyntax := header
  let (env, messages) ← processHeaderCore header.startPos header.imports true opts messages inputCtx
    (mainModule := modStr.toName) (package? := setup.package?) (arts := setup.importArts)
    (headerStx? := header)
  for m in messages.toList do IO.eprintln s!"HDR {← m.data.toString}"
  let cmdState := Command.mkState env messages opts
  let st ← (processCommands.run { inputCtx }).run
    { commandState := cmdState, parserState, cmdPos := parserState.pos }
  let st := st.2
  let env := st.commandState.env
  let cats := (Parser.parserExtension.getState env).categories
  let some tac := cats.find? `tactic | do IO.eprintln "no tactic cat"; return 1
  let tacKinds : Std.HashSet Name := tac.kinds.foldl (fun s k _ => s.insert k) {}
  let mut nerr := 0
  for m in st.commandState.messages.toList do
    if m.severity == .error then
      nerr := nerr + 1
      IO.eprintln s!"{file}: ERROR {m.pos.line}: {← m.data.toString}"
  if (← IO.getEnv "EXTRACT_DEBUG").isSome then
    for cmd in st.commands do
      IO.eprintln s!"{cmd.getKind} {(toString cmd).take 100}"
  for cmd in st.commands do
    let bys := collectBy tacKinds cmd #[]
    if bys.isEmpty then continue
    let some r := cmd.getRange? | continue
    let name := (findDeclId cmd).map (·.toString) |>.getD ""
    let holes := bys.map fun (b, ks) =>
      let br := b.getRange?.get!
      Json.mkObj [("start", br.start.byteIdx), ("stop", br.stop.byteIdx),
        ("kinds", Json.arr ((ks.foldl (fun (s : Std.HashSet Name) k => s.insert k) {}).toArray.map
          (Json.str ·.toString)))]
    let j := Json.mkObj [("file", file), ("module", modStr), ("name", name),
      ("kind", declKind cmd),
      ("start", r.start.byteIdx), ("stop", r.stop.byteIdx),
      ("line", (inputCtx.fileMap.toPosition r.start).line),
      ("holes", Json.arr holes)]
    IO.println j.compress
  return (if nerr > 0 then 2 else 0)
