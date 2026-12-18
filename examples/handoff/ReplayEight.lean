import Lean.Replay
import Lean.CoreM
import Lean.Util.CollectAxioms

open Lean

/- Based on the paired proof replay. Run with the same directory and LEAN_PATH used to build the study.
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
  | ["EightReadings"] =>
    replayModule "EightReadings" [
      `EightReadings.read_edges, `EightReadings.residuals, `EightReadings.slopes,
      `EightReadings.amount_col, `EightReadings.clean, `EightReadings.find_error,
      `EightReadings.repair_error, `EightReadings.correct]
  | ["EightGeometry"] =>
    replayModule "EightGeometry" [
      `EightReadings.retains_seven, `EightReadings.one_report, `EightReadings.seventeen,
      `EightReadings.eighth_row, `EightReadings.extend, `EightReadings.eight_rows,
      `EightReadings.geometric, `EightReadings.pack_eq, `EightReadings.ordinary]
  | ["EightMinimum"] =>
    replayModule "EightMinimum" [
      `EightReadings.flag_iff, `EightReadings.eight_suffice, `EightReadings.tail_survives,
      `EightReadings.eight_needed, `EightReadings.optimum, `EightReadings.exists_iff]
  | ["PairBudget"] =>
    replayModule "PairBudget" [
      `PairBudget.bridge, `PairBudget.three_designs, `PairBudget.little,
      `PairBudget.one_edge, `PairBudget.ask_gap, `PairBudget.isolate,
      `PairBudget.agree_outside_two, `PairBudget.eighteen_needed, `PairBudget.two_is_minimum,
      `PairBudget.triple_budget, `PairBudget.direct_sq, `PairBudget.vote_correct,
      `PairBudget.triple_suffices, `PairBudget.one_pair_minimum]
  | _ => throw <| IO.userError "Pass EightReadings, EightGeometry, EightMinimum or PairBudget."
