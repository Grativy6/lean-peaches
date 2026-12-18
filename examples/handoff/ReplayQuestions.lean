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
  | ["Question"] =>
    replayModule "Question" [
      `WhichQuestion.first_seven, `WhichQuestion.switches_only_last, `WhichQuestion.answer_correct,
      `WhichQuestion.protected_bit, `WhichQuestion.cross_near, `WhichQuestion.cross_decode,
      `WhichQuestion.read_table, `WhichQuestion.interpret_correct, `WhichQuestion.packet_sq,
      `WhichQuestion.actual]
  | ["TwoStories"] =>
    replayModule "TwoStories" [
      `WhichQuestion.left_table, `WhichQuestion.right_table, `WhichQuestion.tie_table,
      `WhichQuestion.different_tables, `WhichQuestion.porch_formula, `WhichQuestion.dust_formula,
      `WhichQuestion.left_packet, `WhichQuestion.right_packet, `WhichQuestion.identical_clean,
      `WhichQuestion.different_last, `WhichQuestion.porch_possible, `WhichQuestion.dust_possible,
      `WhichQuestion.rival_repairs, `WhichQuestion.forced_iff, `WhichQuestion.invariant_AC,
      `WhichQuestion.threshold, `WhichQuestion.query_iff]
  | ["Tags"] =>
    replayModule "Tags" [
      `WhichQuestion.geometry_one, `WhichQuestion.numbers_two, `WhichQuestion.majority_correct,
      `WhichQuestion.everything_three, `WhichQuestion.overlap]
  | ["QuestionCost"] =>
    replayModule "QuestionCost" [
      `WhichQuestion.geometry_needs_one, `WhichQuestion.numbers_need_two, `WhichQuestion.source_needs_three,
      `WhichQuestion.full_needs_three, `WhichQuestion.prices]
  | ["Separated"] =>
    replayModule "Separated" [
      `WhichQuestion.distinguish, `WhichQuestion.separated_price]
  | _ => throw <| IO.userError "Pass one study module name."
