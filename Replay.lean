import Lean
import Lean.Replay

/-!
Fresh kernel replay. Import just the external prerequisites into a second
environment, then submit this project's declarations to the Lean kernel.
Run after lake build, with lake env lean --run Replay.lean.
-/
open Lean

def isProject (name : Name) : Bool := `Lotto |>.isPrefixOf name

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let source ← importModules #[{ module := `Lotto }] {}
  let mut imports : Array Import := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut modules := 0
  let mut thms := 0
  for name in source.header.moduleNames, data in source.header.moduleData do
    if isProject name then
      modules := modules + 1
      for dep in data.imports do
        unless isProject dep.module || imports.any (·.module == dep.module) do
          imports := imports.push dep
      for ci in data.constants do
        -- Match Lean.Environment.replay. Unsafe compiler specializations
        -- and partial programs cannot be dependencies of kernel proofs.
        if ci.isUnsafe || ci.isPartial then continue
        if ci matches .axiomInfo _ then
          throw <| IO.userError s!"Local axiom in {name} at {ci.name}"
        if ci matches .thmInfo _ then thms := thms + 1
        decls := decls.insert ci.name ci
  let base ← importModules imports {}
  if base.header.moduleNames.any isProject then
    throw <| IO.userError "The replay environment already contains project code"
  IO.println s!"Replaying {modules} modules with {thms} theorem declarations"
  -- Private auxiliary names such as _proof_1 are local to a module.
  -- Retain the checked kernel state and start fresh elaborator bookkeeping
  -- for each module in the original topological order.
  let mut checked := base
  for name in source.header.moduleNames, data in source.header.moduleData do
    if isProject name then
      let mut group : Std.HashMap Name ConstantInfo := {}
      for ci in data.constants do
        if ci.isUnsafe || ci.isPartial then continue
        -- A generated equation theorem can be realized by several modules.
        -- An earlier proof is reusable only for the very same statement.
        if let some prev := checked.toKernelEnv.find? ci.name then
          unless prev.type == ci.type && prev.levelParams == ci.levelParams &&
            (prev matches .thmInfo _) && (ci matches .thmInfo _) do
            throw <| IO.userError s!"Incompatible duplicate {ci.name}"
        else
          group := group.insert ci.name ci
      let env ← Lean.Environment.replay group checked
      checked := Lean.Environment.ofKernelEnv env.toKernelEnv
      IO.println s!"Checked {name}"
  for (n, ci) in decls do
    if ci matches .thmInfo _ then
      unless checked.constants.contains n do throw <| IO.userError s!"Missing theorem {n}"
  for n in [`Lotto.threshold, `Lotto.extension_threshold, `Lotto.minimum30,
            `Lotto.minimum31, `Lotto.witness31_valid] do
    unless decls.contains n && checked.constants.contains n do
      throw <| IO.userError s!"Expected theorem missing: {n}"
  IO.println "Kernel replay passed."
