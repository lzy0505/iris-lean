import Lean
/-!
`ipctx`: dump, for every constant of the given modules, name / kind / module / source range and the
constants its type and value mention (one JSON object per line).  Used by `ctxpack.py build`.

usage: ipctx OUT.jsonl PREFIX1,PREFIX2 Module1 Module2 ...     (LEAN_PATH must be set)
-/
open Lean

def kindOf (env : Environment) (n : Name) (ci : ConstantInfo) : String :=
  match ci with
  | .thmInfo _ => "thm"
  | .defnInfo _ => "def"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom"
  | .inductInfo _ => if isClass env n then "class" else if isStructure env n then "struct" else "ind"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"
  | .quotInfo _ => "quot"

unsafe def main (args : List String) : IO UInt32 := do
  let out :: pfxs :: mods := args | do IO.eprintln "usage: ipctx OUT PREFIXES MODULES.."; return 1
  let pfxs := pfxs.splitOn ","
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let imports : Array Import := mods.toArray.map fun m => { module := m.toName, importAll := true }
  let env ← importModules imports {} (loadExts := true) (level := .private)
  let modNames := env.header.moduleNames
  let isProj (m : Name) : Bool := pfxs.any fun p => p == m.getRoot.toString
  let h ← IO.FS.Handle.mk out .write
  -- module import graph
  for i in [0:modNames.size] do
    let m := modNames[i]!
    if isProj m then
      let imps := env.header.moduleData[i]!.imports
      h.putStrLn (Json.mkObj [("mod", m.toString), ("imports", Json.arr (imps.map fun im =>
        Json.mkObj [("m", im.module.toString), ("pub", im.isExported), ("all", im.importAll)]))]).compress
  let projConst (c : Name) : Bool :=
    match env.getModuleIdxFor? c with
    | some i => isProj modNames[i.toNat]!
    | none => false
  let consts := env.constants.fold (init := #[]) fun acc n ci => acc.push (n, ci)
  for (n, ci) in consts do
    let some mi := env.getModuleIdxFor? n | continue
    let m := modNames[mi.toNat]!
    unless isProj m do continue
    if ci matches .recInfo _ then continue
    let k := kindOf env n ci
    let rng := (declRangeExt.find? (level := .exported) env n <|> declRangeExt.find? (level := .server) env n)
    let tcs := ci.type.getUsedConstants
    let vcs := match ci with
      | .defnInfo v => v.value.getUsedConstants
      | .thmInfo v => v.value.getUsedConstants
      | .opaqueInfo v => v.value.getUsedConstants
      | _ => #[]
    let vcs := vcs.filter projConst
    let mut fields : Array (String × Json) := #[
      ("n", n.toString), ("k", k), ("m", m.toString),
      ("t", toJson (tcs.map (·.toString))), ("v", toJson (vcs.map (·.toString)))]
    if let some r := rng then
      fields := fields.push ("l", r.range.pos.line) |>.push ("e", r.range.endPos.line)
        |>.push ("sl", r.selectionRange.pos.line) |>.push ("sc", r.selectionRange.pos.column)
        |>.push ("c", r.range.pos.column)
    if Meta.isInstanceCore env n then fields := fields.push ("inst", true)
    if isPrivateName n then
      fields := fields.push ("priv", true) |>.push ("u", (privateToUserName n).toString)
    if (privateToUserName n).isInternalDetail then fields := fields.push ("aux", true)
    if (getReducibilityStatusCore env n) matches .reducible then fields := fields.push ("red", true)
    if let some info := getStructureInfo? env n then
      fields := fields.push ("fields", toJson (info.fieldNames.map (·.toString)))
    if env.isProjectionFn n then fields := fields.push ("proj", true)
    unless ci matches .thmInfo _ do
      let isP ← (do
        let (b, _) ← (Meta.isProp ci.type).run' {} {} |>.toIO
          { fileName := "<ipctx>", fileMap := default } { env := env }
        pure b) <|> pure false
      if isP then fields := fields.push ("prop", true)
    h.putStrLn (Json.mkObj fields.toList).compress
  h.flush
  return 0
