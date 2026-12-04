import CleanPeaches

-- The external client's accepted implication uses the stock proposition explicitly.
example : CleanPeaches.SubpowerRowEnergy → _root_.RiemannHypothesis :=
  CleanPeaches.rh_of_subpower_row_energy

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for name in env.header.moduleNames do
    for forbidden in [`New, `Lib, `Statements, `TauCeti, `CleanPeaches.PrimeEndpoint] do
      if forbidden.isPrefixOf name then throwError "Unexpected dependency {name}"
  if env.contains `CleanPeaches.riemannHypothesis then
    throwError "Reassess the open endpoint against the unconditional release test."

#print axioms CleanPeaches.rh_of_subpower_row_energy
#print axioms CleanPeaches.Refit.rh_of_late_best
#print axioms CleanPeaches.SixthCut.reverse_beats_forward
#print axioms CleanPeaches.SixthCut.finite_witness
#print axioms CleanPeaches.finiteWindow_iff_subpower
#print axioms CleanPeaches.rh_of_finite_windows
