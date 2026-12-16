import GridSum

/-! At the same threshold, two erasures can hide whether dominance holds.
With an unknown total even one erasure can change the answer. -/
namespace BinarySlices
open Finset

theorem split_pair (n : ℕ) (lo : 2 ≤ n) :
    ∃ R : Finset ℝ,
      partialRecord (spectrum edge (range (n+1))) R 2 ∧
      partialRecord (spectrum (bumped n 2) (range (n+1))) R 2 ∧
      mass edge (range (n+1)) = mass (bumped n 2) (range (n+1)) ∧
      apart edge (range (n+1)) 1 ∧ apart (bumped n 2) (range (n+1)) 1 ∧
      ¬dominates edge (range (n+1)) 1 ∧ dominates (bumped n 2) (range (n+1)) 1 := by
  let S := range (n+1)
  obtain ⟨e,h,two,fail⟩ := sharp (n+1) (by omega)
  have b := bump_total n 2
  have b' : mass (bumped n 2) S = (2:ℝ)^(n+1)+1 := by
    norm_num at b
    unfold S
    linarith
  have eqG : (((2:ℕ)^(n+1) + 1 : ℕ) : ℝ) = (2:ℝ)^(n+1)+1 := by norm_num
  have eSub := subset_grid edge_int (e.le.trans_eq eqG.symm)
  have bSub := subset_grid (bump_int n 2) (b'.le.trans_eq eqG.symm)
  have left := overlap (k:=2) eSub bSub (by
    rw [grid_card,sums_count one_pos (bump_sep n 2),card_range])
  have right := overlap (k:=2) bSub eSub (by
    rw [grid_card,sums_count one_pos h,card_range])
  rw [inter_comm] at right
  refine ⟨_,left,right,e.trans b'.symm,h,bump_sep n 2,?_,bump_dom n 2⟩
  intro dom
  linarith [dom 2 two]

theorem unknown_total (n : ℕ) :
    let S := range (n+1)
    let w := fun i : ℕ => (2:ℝ)^i
    ∃ R : Finset ℝ,
      partialRecord (spectrum w S) R 1 ∧
      partialRecord (spectrum (bumped n 1) S) R 1 ∧
      mass w S + 1 = mass (bumped n 1) S ∧
      apart w S 1 ∧ apart (bumped n 1) S 1 := by
  have gridEq : ((2^(n+1) : ℕ) : ℝ) = (2:ℝ)^(n+1) := by norm_num
  have h := powers (n+1)
  have e : mass (bumped n 1) (range (n+1)) = (2:ℝ)^(n+1) := by
    rw [bump_total]
    norm_num
  have sub := subset_grid (b:=2^(n+1)) normal_int (h.le.trans (sub_le_self _ one_pos.le) |>.trans_eq gridEq.symm)
  have sub' := subset_grid (b:=2^(n+1)) (bump_int n 1) (e.le.trans_eq gridEq.symm)
  have left := overlap (k:=1) sub sub' (by
    rw [grid_card,sums_count one_pos (bump_sep n 1),card_range])
  have right := overlap (k:=1) sub' sub (by
    rw [grid_card,sums_count one_pos (normal (n+1)),card_range])
  rw [inter_comm] at right
  exact ⟨_,left,right,by rw [e,h,sub_add_cancel],normal _,bump_sep n 1⟩

#print axioms split_pair
#print axioms unknown_total
end BinarySlices
