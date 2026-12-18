import Lean.Replay

open Lean

/-- Load only the dependencies, then submit the safe declarations back to the
same Lean kernel. Run from the directory containing Diagonal.olean. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let (data, _region) ← readModuleData "Diagonal.olean"
  let base ← importModules data.imports {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut skipped := 0
  for c in data.constants do
    if c.isPartial then
      throw <| IO.userError s!"Partial declaration {c.name}"
    if let .axiomInfo _ := c then
      throw <| IO.userError s!"New axiom {c.name}"
    -- Lean.Replay excludes unsafe compiler helpers. Account for them here.
    if c.isUnsafe then
      skipped := skipped + 1
      continue
    decls := decls.insert c.name c
  let replayed ← Environment.replay decls base
  IO.println s!"Excluded {skipped} unsafe entries from kernel replay."
  for n in [`Diagonal.roundtrip,
            `Diagonal.balance_restore,
            `Diagonal.pairs_restore,
            `Diagonal.size_restore,
            `Diagonal.budget,
            `Diagonal.fiber_card,
            `Diagonal.bits_iff,
            `Diagonal.seventeen,
            `Diagonal.forget_sign,
            `Diagonal.read_mark,
            `Diagonal.restored,
            `Diagonal.frobenius,
            `Diagonal.length_sq,
            `Diagonal.line_angle,
            `Diagonal.golden,
            `Diagonal.simplex,
            `Diagonal.gap_pos,
            `Diagonal.six_iff,
            `Diagonal.sum_marks,
            `Diagonal.weight_size,
            `Diagonal.weight_injective,
            `Diagonal.full_unique,
            `Diagonal.read_full,
            `Diagonal.read_full_iff,
            `Diagonal.matrix_card,
            `Diagonal.forty_five,
            `Diagonal.displacement,
            `Diagonal.diag_norm,
            `Diagonal.diagonal_identity,
            `Diagonal.triangle] do
    unless !base.contains n && replayed.contains n do
      throw <| IO.userError s!"Could not confirm {n} after replay."
    IO.println s!"Checked {n}"
  IO.println s!"Kernel replay completed for {decls.size} safe local declarations."
