import OneBudget
import Lean

/-! Complete transitive axiom audit for the local probe results. -/
open Lean Elab Command in
run_cmd do
  let results := [
    ``RingLab.Shared.same_places,
    ``RingLab.Shared.harmonics,
    ``RingLab.Shared.squares,
    ``RingLab.Shared.fourier,
    ``RingLab.Shared.exactV,
    ``RingLab.Shared.small_weights,
    ``RingLab.Shared.error,
    ``RingLab.Shared.seventh,
    ``RingLab.Shared.half_step,
    ``RingLab.Shared.start,
    ``RingLab.Shared.near_bounds,
    ``RingLab.Shared.far_bounds,
    ``RingLab.Shared.err_pos,
    ``RingLab.Shared.expense_pos,
    ``RingLab.Shared.tolerance,
    ``RingLab.Shared.cost,
    ``RingLab.Shared.covered,
    ``RingLab.Shared.no_gap,
    ``RingLab.Shared.bounds,
    ``RingLab.Shared.difference,
    ``RingLab.Shared.pair_error,
    ``RingLab.Shared.precision,
    ``RingLab.Shared.six_shared,
    ``RingLab.Shared.regular_blind,
    ``RingLab.Shared.separate_lower,
    ``RingLab.Shared.price_eq,
    ``RingLab.Shared.price_range,
    ``RingLab.Shared.paid_iff,
    ``RingLab.Shared.best_joint]
  for claim in results do
    let deps ← collectAxioms claim
    for ax in deps do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{claim} relies on {ax}"
    logInfo m!"{claim} | {deps}"
  logInfo m!"{results.length} named results checked."
