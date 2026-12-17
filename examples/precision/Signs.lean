import Mathlib.Tactic

/-! What survives a record of magnitudes? -/
namespace SignedTerms
open Finset

/-- The same two magnitudes can produce zero or twice the size.
The gap can exceed any proposed bound. -/
theorem arbitrarily_large (B : ℝ) :
    ∃ x y z : ℝ, B < |x| ∧ |y| = |z| ∧ x+y = 0 ∧ B < x+z := by
  let x := |B|+1
  have large : B < x := by unfold x; linarith [le_abs_self B]
  have pos : 0 < x := by unfold x; positivity
  exact ⟨x,-x,x,large.trans_le (le_abs_self _),abs_neg _,add_neg_cancel _,by linarith⟩

/-- Equal inner values count with multiplicity. The outer signs survive. -/
theorem collect {I J V : Type*} [AddCommMonoid V] (outer : Finset I)
    (survive : I → Finset J) (term : I → J → V) (rep : I → V)
    (same : ∀ i ∈ outer, ∀ j ∈ survive i, term i j = rep i) :
    (∑ i ∈ outer, ∑ j ∈ survive i, term i j) =
      ∑ i ∈ outer, (survive i).card • rep i := by
  refine sum_congr rfl (fun i hi ↦ ?_)
  exact (sum_congr rfl (same i hi)).trans (sum_const _)

end SignedTerms
