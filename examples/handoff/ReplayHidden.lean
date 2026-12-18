import Lean.Replay

open Lean

/-- Load only the dependencies, then submit the safe declarations back to the
same Lean kernel. Run from the directory containing HiddenSimplex.olean. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let (data, _region) ← readModuleData "HiddenSimplex.olean"
  let base ← importModules data.imports {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  for c in data.constants do
    if c.isUnsafe || c.isPartial then
      throw <| IO.userError s!"Unsafe or partial declaration {c.name}"
    if let .axiomInfo _ := c then
      throw <| IO.userError s!"New axiom {c.name}"
    decls := decls.insert c.name c
  let replayed ← Environment.replay decls base
  for n in [`HiddenSimplex.zero_sum_metric, `HiddenSimplex.mass,
            `HiddenSimplex.split_metric, `HiddenSimplex.lattice_metric,
            `HiddenSimplex.exists_lift, `HiddenSimplex.no_pairs,
            `HiddenSimplex.corner_sum, `HiddenSimplex.corner_gaps,
            `HiddenSimplex.lift_dimension, `HiddenSimplex.vertex_dimension,
            `HiddenSimplex.weights, `HiddenSimplex.seventeen,
            `HiddenSimplex.rim_sum, `HiddenSimplex.axis_coord,
            `HiddenSimplex.integer_table, `HiddenSimplex.octahedron_table,
            `HiddenSimplex.octahedron, `HiddenSimplex.midpoint_table,
            `HiddenSimplex.at_two, `HiddenSimplex.barycentric,
            `HiddenSimplex.edge_midpoint, `HiddenSimplex.cloud_dimension,
            `HiddenSimplex.unique_allocation, `HiddenSimplex.layer_sum,
            `HiddenSimplex.layer_metric, `HiddenSimplex.count_at_eight,
            `HiddenSimplex.counts] do
    unless !base.contains n && replayed.contains n do
      throw <| IO.userError s!"Could not confirm {n} after replay."
    IO.println s!"Checked {n}"
  IO.println s!"Kernel replay completed for {decls.size} safe local declarations."
