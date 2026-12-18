import Lean.Replay

open Lean

/-- Load only the dependencies, then submit the safe declarations back to the
same Lean kernel. Run from the directory containing GeometricParity.olean. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let (data, _region) ← readModuleData "GeometricParity.olean"
  let base ← importModules data.imports {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  for c in data.constants do
    if c.isUnsafe || c.isPartial then
      throw <| IO.userError s!"Unsafe or partial declaration {c.name}"
    if let .axiomInfo _ := c then
      throw <| IO.userError s!"New axiom {c.name}"
    decls := decls.insert c.name c
  let replayed ← Environment.replay decls base
  for n in [`GeometricParity.measurement_sq,
            `GeometricParity.edges_iff,
            `GeometricParity.cuts_injective,
            `GeometricParity.realize,
            `GeometricParity.six_needed,
            `GeometricParity.seven_needed,
            `GeometricParity.one_report,
            `GeometricParity.seven_rows,
            `GeometricParity.geometric_check,
            `GeometricParity.parity,
            `GeometricParity.repair_correct,
            `GeometricParity.repair_distance,
            `GeometricParity.decode_correct,
            `GeometricParity.any_six,
            `GeometricParity.seven_suffice,
            `GeometricParity.optimum,
            `GeometricParity.exists_iff] do
    unless !base.contains n && replayed.contains n do
      throw <| IO.userError s!"Could not confirm {n} after replay."
    IO.println s!"Checked {n}"
  IO.println s!"Kernel replay completed for {decls.size} safe local declarations."
