import Lean.Replay
import Lean.CoreM
import Lean.Util.CollectAxioms

open Lean

/- Run with the same directory and LEAN_PATH used to build the study.
   Re-submit every local declaration to the Lean kernel, then inspect the
   transitive axiom dependencies of the public results. -/
def replayModule (file : String) (names : List Name) : IO Unit := do
  initSearchPath (← findSysroot)
  let (data, _) ← readModuleData (file ++ ".olean")
  let base ← importModules data.imports {}
  let mut entries : Std.HashMap Name ConstantInfo := {}
  for c in data.constants do
    if c.isUnsafe || c.isPartial then
      throw <| IO.userError s!"Unsafe or partial declaration {c.name}"
    if let .axiomInfo _ := c then
      throw <| IO.userError s!"New axiom {c.name}"
    entries := entries.insert c.name c
  let checked ← Environment.replay entries base
  for n in names do
    unless !base.contains n && checked.contains n do
      throw <| IO.userError s!"Missing local theorem {n}"
    let (used, _) ← (collectAxioms (m := CoreM) n).toIO
      { fileName := file ++ ".lean", fileMap := default } { env := checked }
    for ax in used do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throw <| IO.userError s!"Unexpected axiom {ax} in {n}"
    IO.println s!"Checked {n} {used}"
  IO.println s!"Replayed {entries.size} local declarations. Audited {names.length} named results."

def main (args : List String) : IO Unit := do
  match args with
  | ["PairStretch"] =>
    replayModule "PairStretch" [
      `PairStretch.by_axis, `PairStretch.expansion, `PairStretch.difference,
      `PairStretch.single_corner, `PairStretch.corner_distance, `PairStretch.corner_iff,
      `PairStretch.zero_budget, `PairStretch.lattice, `PairStretch.lattice_iff,
      `PairStretch.simplex_dimension, `PairStretch.span_corners, `PairStretch.full_dimension,
      `PairStretch.recover, `PairStretch.via_table, `PairStretch.same_metric_iff,
      `PairStretch.pair_bend, `PairStretch.same_pairs_iff, `PairStretch.batch_bend,
      `PairStretch.translation, `PairStretch.bend_distance, `PairStretch.prescribe,
      `PairStretch.scale_gaps, `PairStretch.unbounded_gap, `PairStretch.skew_pairs, `PairStretch.skew_gap,
      `PairStretch.skew_injective, `PairStretch.skew_not_equal, `PairStretch.skew_regular, `PairStretch.seventeen_moves,
      `PairStretch.hundredfold]
  | ["Comparison"] =>
    replayModule "Comparison" [`PairComparison.one_layer_iff_all,
      `PairComparison.sticks_pair, `PairComparison.missing_entry]
  | _ => throw <| IO.userError "Pass PairStretch or Comparison."
