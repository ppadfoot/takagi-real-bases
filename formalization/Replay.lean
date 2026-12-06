import Lean.Replay

/-! Reload the project declarations into a kernel environment containing
only the external imports. Both private lemmas and public theorems are replayed. -/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mut unvisited := #[`Takagi]
  let mut visited : NameSet := {}
  let mut externalImports : Array Import := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  while !unvisited.isEmpty do
    let mod := unvisited.back!
    unvisited := unvisited.pop
    if visited.contains mod then continue
    visited := visited.insert mod
    let (data, _) ← readModuleData (← findOLean mod)
    for dep in data.imports do
      if (`Takagi).isPrefixOf dep.module then
        unvisited := unvisited.push dep.module
      else if !externalImports.any (fun i => i.module == dep.module) then
        externalImports := externalImports.push dep
    for ci in data.constants do
      if ci.isAxiom then
        throw <| IO.userError s!"Cannot replay project declaration {ci.name}"
      -- Lean emits unsafe compiler helpers alongside mathematical declarations.
      if ci.isUnsafe || ci.isPartial then continue
      decls := decls.insert ci.name ci
  if decls.isEmpty then throw <| IO.userError "No project declarations to replay"
  let base ← importModules externalImports {} (trustLevel := 0)
  for (name, _) in decls.toList do
    if base.contains name then throw <| IO.userError s!"Base already contains {name}"
  let checked ← Environment.replay decls base
  for (name, _) in decls.toList do
    unless checked.contains name do
      throw <| IO.userError s!"Replay omitted {name}"
  IO.println s!"Kernel replay passed for {decls.size} declarations from {visited.toList.length} project modules."
