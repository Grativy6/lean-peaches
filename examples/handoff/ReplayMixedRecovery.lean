import Lean.Replay

open Lean

/-- Load only the dependencies, then submit the safe declarations back to the
same Lean kernel. Run from the directory containing MixedRecovery.olean. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let (data, _region) ← readModuleData "MixedRecovery.olean"
  let base ← importModules data.imports {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  for c in data.constants do
    if c.isUnsafe || c.isPartial then
      throw <| IO.userError s!"Unsafe or partial declaration {c.name}"
    if let .axiomInfo _ := c then
      throw <| IO.userError s!"New axiom {c.name}"
    decls := decls.insert c.name c
  let replayed ← Environment.replay decls base
  for n in [`MixedRecovery.splice,
            `MixedRecovery.realize_difference,
            `MixedRecovery.necessary,
            `MixedRecovery.lower_bound,
            `MixedRecovery.unique_fit,
            `MixedRecovery.decoder_correct,
            `MixedRecovery.criterion,
            `MixedRecovery.answer_correct,
            `MixedRecovery.locate_iff,
            `MixedRecovery.peel,
            `MixedRecovery.one_report,
            `MixedRecovery.polynomial_row,
            `MixedRecovery.six_values,
            `MixedRecovery.any_six,
            `MixedRecovery.construction,
            `MixedRecovery.exists_iff,
            `MixedRecovery.optimum,
            `MixedRecovery.no_parallel,
            `MixedRecovery.finite_cap] do
    unless !base.contains n && replayed.contains n do
      throw <| IO.userError s!"Could not confirm {n} after replay."
    IO.println s!"Checked {n}"
  IO.println s!"Kernel replay completed for {decls.size} safe local declarations."
