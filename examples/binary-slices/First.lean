import TwoSpare

/-! Remove a smallest weight below two spacings. The original peeling
argument still applies under a slightly larger total than its threshold. -/
namespace BinarySlices
open Finset

variable {V : Type} {w : V → ℝ} {S : Finset V} {d : ℝ}

def dominates (w : V → ℝ) (S : Finset V) (d : ℝ) : Prop :=
  ∀ i ∈ S, mass w (smaller w S i) + d ≤ w i

theorem small_first (non : ∀ i ∈ S, 0 ≤ w i) (pos : 0 < d)
    (spaced : apart w S d) (cap : mass w S < ((2:ℝ)^S.card + 3)*d)
    {x : V} (hx : x ∈ S) (low : ∀ i ∈ S, w x ≤ w i) (small : w x < 2*d) :
    dominates w S d := by
  classical
  have ge := least_slice non pos spaced hx
  have split : w x + mass w (S.erase x) = mass w S := add_sum_erase _ _ hx
  rw [← card_erase_add_one hx,pow_succ] at cap
  have scale := mul_le_mul_of_nonneg_left ge
    (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) (S.erase x).card)
  have cap' : mass w (S.erase x) < ((2:ℝ)^(S.erase x).card+1)*(w x+d) := by
    linarith
  intro y hy
  by_cases eq : y=x
  · subst y
    have nil : smaller w S x = ∅ := by
      ext i
      simpa [smaller] using low i
    rw [nil]; simpa [mass] using ge
  have lt := strict_weights pos spaced hx hy eq (low y hy)
  have rem := near _ (fun i hi => non i (mem_of_mem_erase hi))
    (by linarith : 0 < w x+d) (remove_min spaced hx small) cap' y (mem_erase.mpr ⟨eq,hy⟩)
  rw [peel_smaller hx lt]
  unfold mass at *
  rw [sum_insert (by simp [smaller])]
  linarith

theorem min_at_failure (non : ∀ i ∈ S, 0 ≤ w i) (pos : 0 < d)
    (spaced : apart w S d) (cap : mass w S < ((2:ℝ)^S.card + 3)*d)
    (broken : ¬dominates w S d) : ∀ i ∈ S, 2*d ≤ w i := by
  intro i hi
  obtain ⟨x,hx,low⟩ := exists_min_image S w ⟨i,hi⟩
  by_contra! small
  exact broken (small_first non pos spaced cap hx low (lt_of_le_of_lt (low i hi) small))

/-- Two or more weights all at least two spacings need the full
boundary width, even inside a larger list. -/
theorem lower_mass (two : 2 ≤ S.card) (pos : 0 < d)
    (spaced : apart w S d) (big : ∀ i ∈ S, 2*d ≤ w i) :
    ((2:ℝ)^S.card+1)*d ≤ mass w S := by
  obtain ⟨x,hx,low⟩ := exists_min_image S w (card_pos.mp (by omega))
  have non (i : V) (hi : i ∈ S) : 0 ≤ w i := by linarith [big _ hi]
  linarith [margins two non spaced hx low,big _ hx]

#print axioms min_at_failure
#print axioms lower_mass
end BinarySlices
