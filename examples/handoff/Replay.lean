import Lean.Replay

open Lean

/-- Load only the dependencies, then submit the new declarations back to the
same Lean kernel. Run from the directory containing HistorySimplex.olean. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let (data, _region) ← readModuleData "HistorySimplex.olean"
  let base ← importModules data.imports {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  for c in data.constants do
    if c.isUnsafe || c.isPartial then
      throw <| IO.userError s!"Unsafe or partial declaration {c.name}"
    if let .axiomInfo _ := c then
      throw <| IO.userError s!"New axiom {c.name}"
    decls := decls.insert c.name c
  let replayed ← Environment.replay decls base
  for n in [`HistorySimplex.independent,
            `HistorySimplex.dimension_bound,
            `HistorySimplex.profile_answer,
            `HistorySimplex.profile_gaps,
            `HistorySimplex.full_simplex,
            `HistorySimplex.fits_iff,
            `HistorySimplex.gaps_injective,
            `HistorySimplex.handoff_iff,
            `HistorySimplex.initially_held,
            `HistorySimplex.clears_iff,
            `HistorySimplex.chairs_iff,
            `HistorySimplex.fourth_chair,
            `HistorySimplex.seventeen] do
    unless !base.contains n && replayed.contains n do
      throw <| IO.userError s!"Could not confirm {n} after replay."
    IO.println s!"Checked {n}"
  IO.println s!"Kernel replay completed for {decls.size} local declarations."
