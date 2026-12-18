import Lean.Replay

open Lean

/-- Load only the dependencies, then submit the safe declarations back to the
same Lean kernel. Run from the directory containing OneLie.olean. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let (data, _region) ← readModuleData "OneLie.olean"
  let base ← importModules data.imports {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  for c in data.constants do
    if c.isUnsafe || c.isPartial then
      throw <| IO.userError s!"Unsafe or partial declaration {c.name}"
    if let .axiomInfo _ := c then
      throw <| IO.userError s!"New axiom {c.name}"
    decls := decls.insert c.name c
  let replayed ← Environment.replay decls base
  for n in [`OneLie.tail_survives,
            `OneLie.eight_needed,
            `OneLie.one_layer,
            `OneLie.extra_row,
            `OneLie.eight_rows,
            `OneLie.checks_zero,
            `OneLie.directions,
            `OneLie.syndrome,
            `OneLie.amend_correct,
            `OneLie.square_recovery,
            `OneLie.fixed_squares,
            `OneLie.corrected_packet,
            `OneLie.locate_iff,
            `OneLie.all_clear,
            `OneLie.found,
            `OneLie.answer_correct,
            `OneLie.eight_suffice,
            `OneLie.optimum,
            `OneLie.exists_iff,
            `OneLie.small_layer,
            `OneLie.unpack_exact,
            `OneLie.small_rows,
            `OneLie.small_zero,
            `OneLie.small_directions,
            `OneLie.small_correct,
            `OneLie.small_locate,
            `OneLie.two_pairs_suffice] do
    unless !base.contains n && replayed.contains n do
      throw <| IO.userError s!"Could not confirm {n} after replay."
    IO.println s!"Checked {n}"
  IO.println s!"Kernel replay completed for {decls.size} safe local declarations."
