import Lean.Replay

open Lean

/-- Load only the dependencies, then submit the safe declarations back to the
same Lean kernel. Run from the directory containing PairSums.olean. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let (data, _region) ← readModuleData "PairSums.olean"
  let base ← importModules data.imports {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  for c in data.constants do
    if c.isUnsafe || c.isPartial then
      throw <| IO.userError s!"Unsafe or partial declaration {c.name}"
    if let .axiomInfo _ := c then
      throw <| IO.userError s!"New axiom {c.name}"
    decls := decls.insert c.name c
  let replayed ← Environment.replay decls base
  for n in [`PairSums.decompose, `PairSums.difference,
            `PairSums.vertex_formula, `PairSums.vertex_distance,
            `PairSums.hull_eq, `PairSums.simplex_iff,
            `PairSums.regular_iff, `PairSums.any_scale_iff,
            `PairSums.lattice, `PairSums.exact_iff,
            `PairSums.one_report_iff_all, `PairSums.regular_simplex_iff,
            `PairSums.table_identity, `PairSums.read_table,
            `PairSums.same_metric_iff, `PairSums.twist_pair,
            `PairSums.twist_isometry, `PairSums.twist_translation,
            `PairSums.zero_budget, `PairSums.center_gaps,
            `PairSums.skew_pairs, `PairSums.skew_separation,
            `PairSums.skew_not_regular] do
    unless !base.contains n && replayed.contains n do
      throw <| IO.userError s!"Could not confirm {n} after replay."
    IO.println s!"Checked {n}"
  IO.println s!"Kernel replay completed for {decls.size} safe local declarations."
