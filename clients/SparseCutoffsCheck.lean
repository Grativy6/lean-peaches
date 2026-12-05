import clients.SparseCutoffs

open CleanPeaches CleanPeaches.PaidWindow CleanPeaches.SparseCutoffs

namespace SparseCutoffsCheck

set_option maxRecDepth 10000 in
theorem first_nominations : pick 0 = 2 ∧ pick 1 = 4 ∧ pick 2 = 27 := by decide +kernel

set_option maxRecDepth 10000 in
/-- An actual competing cutoff with a larger first error and a smaller
square-bill/allowance ratio. Both cutoffs fit the ordinary budget. -/
theorem four_and_seven :
    7 ∈ eligible 1 ∧ signal 4 = 53/420 ∧ signal 7 = 27551/30030 ∧
      ((dyadic 7).bill 7)^2/8 < ((dyadic 4).bill 4)^2/5 ∧ Pays 4 ∧ Pays 7 := by
  unfold Pays
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
example : Pays 27 := by unfold Pays; decide +kernel

example (j k : ℕ) (starts : 2*pick j < k) (ends : k ≤ (dyadic (pick j)).window (pick j)) :
    (dyadic (pick j)).value k ≠ 1 := no_exact_shared_cell j k starts ends

#print axioms CleanPeaches.SparseCutoffs.pick_spec
#print axioms CleanPeaches.SparseCutoffs.separated
#print axioms CleanPeaches.SparseCutoffs.can_skip_iff
#print axioms CleanPeaches.SparseCutoffs.first_reading
#print axioms CleanPeaches.SparseCutoffs.first_ne_one
#print axioms CleanPeaches.SparseCutoffs.no_exact_shared_cell
#print axioms CleanPeaches.SparseCutoffs.square_of_centered
#print axioms CleanPeaches.SparseCutoffs.nonvanishing_of_often_selected
#print axioms first_nominations
#print axioms four_and_seven

end SparseCutoffsCheck
