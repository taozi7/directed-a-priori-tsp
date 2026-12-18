import Lean.Replay

/-!
After `lake build Gap`, run `lake env lean --run Replay.lean` in the package root.
Read the compiled project and replay its safe declarations, in module order,
into a fresh environment containing only the external imports. Lean's kernel
checks the new declarations. External libraries are imported as usual.
-/

open Lean

private def isProject (m : Name) : Bool := (`Gap).isPrefixOf m

private def checkCoverage (env : Environment) : IO Unit := do
  let root := System.FilePath.mk "Gap"
  for path in ← root.walkDir do
    unless path.extension == some "lean" do continue
    let parts := (path.withExtension "").components.drop root.components.length
    let mod := parts.foldl Name.str `Gap
    unless env.header.moduleNames.contains mod do
      throw <| IO.userError s!"Missing import {mod} for {path}"

/-- Independent modules may each generate the same equation theorem.
Lean checks name, type and universes on import. Replay even the redundant
proof under a fresh name, preserving the type and proof term. -/
private def duplicate (ci : ConstantInfo) (serial : Nat) : IO ConstantInfo := do
  let .thmInfo thm := ci
    | throw <| IO.userError s!"Duplicate non-theorem {ci.name}"
  let name := Name.num `_GapReplayCopy serial
  return .thmInfo { thm with name, all := [name] }

def main : IO Unit := do
  initSearchPath (← findSysroot) [".lake/build/lib/lean"]
  let project ← importModules #[{ module := `Gap }] {}
  checkCoverage project
  let mut imports := #[]
  for m in project.header.moduleNames, data in project.header.moduleData do
    if isProject m then
      for dep in data.imports do
        unless isProject dep.module do imports := imports.push dep
  let mut env ← importModules imports {} (trustLevel := 0)
  if env.header.moduleNames.any isProject then
    throw <| IO.userError "The starting environment already contains a Gap module"
  let mut modules := 0
  let mut checked := 0
  let mut skipped := 0
  let mut copies := 0
  for m in project.header.moduleNames, data in project.header.moduleData do
    unless isProject m do continue
    modules := modules + 1
    let mut decls : Std.HashMap Name ConstantInfo := {}
    for ci in data.constants do
      -- Lean.Replay skips unsafe and partial declarations. Restrict this to internal
      -- compiler artifacts and the compiler's recursive implementations.
      if ci.isUnsafe || ci.isPartial then
        unless ci.name.isInternal || (ci.name matches .str _ "_unsafe_rec") do
          throw <| IO.userError s!"Unsafe or partial declaration {ci.name} in {m}"
        skipped := skipped + 1
        continue
      if let .axiomInfo _ := ci then
        throw <| IO.userError s!"Project axiom {ci.name} in {m}"
      let entry ← if env.constants.contains ci.name then do
          copies := copies + 1
          duplicate ci copies
        else pure ci
      decls := decls.insert entry.name entry
    try
      env ← env.replay decls
    catch e =>
      throw <| IO.userError s!"Kernel replay failed in {m}: {e}"
    for (name, _) in decls do
      unless env.constants.contains name do
        throw <| IO.userError s!"Missing replayed declaration {name} in {m}"
    -- Preserve the kernel state and clear the elaborator's per-module
    -- table, which indexes private names without their module prefix.
    env := Environment.ofKernelEnv env.toKernelEnv
    checked := checked + decls.size
  if checked == 0 then throw <| IO.userError "No project declarations found"
  IO.println s!"Kernel replay checked {checked} declarations across {modules} Gap modules."
  IO.println s!"Included {copies} repeated theorem proofs. Skipped {skipped} unsafe or partial compiler declarations."
