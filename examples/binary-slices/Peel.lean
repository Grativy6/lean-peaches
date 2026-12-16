import Margins

/-! Remove the smallest slice and use both translations of every
remaining sum to improve the spacing for the next step. -/
namespace BinarySlices
open Finset

variable {V : Type} [DecidableEq V] {S : Finset V} {w : V → ℝ} {d : ℝ} {x : V}

theorem remove_min (spaced : apart w S d) (hx : x ∈ S)
    (upper : w x < 2*d) : apart w (S.erase x) (w x+d) := by
  have spread (A B : Finset V) (ha : A ⊆ S.erase x) (hb : B ⊆ S.erase x)
      (order : mass w A + d ≤ mass w B) : mass w A + (w x+d) ≤ mass w B := by
    have xa : x ∉ A := fun h => (mem_erase.mp (ha h)).1 rfl
    have xb : x ∉ B := fun h => (mem_erase.mp (hb h)).1 rfl
    have ne : insert x A ≠ B := fun eq => xb (eq ▸ mem_insert_self ..)
    have high := spaced _ (insert_subset hx (ha.trans (erase_subset ..)))
      _ (hb.trans (erase_subset ..)) ne
    have e : mass w (insert x A) = w x + mass w A := sum_insert xa
    rcases high with l|l <;> linarith
  intro A ha B hb ne
  rcases spaced A (ha.trans (erase_subset ..)) B (hb.trans (erase_subset ..)) ne with l|l
  · exact .inl (spread _ _ ha hb l)
  exact .inr (spread _ _ hb ha l)

omit [DecidableEq V] in
theorem strict_weights (pos : 0 < d) (spaced : apart w S d)
    (hx : x ∈ S) {y : V} (hy : y ∈ S) (ne : y ≠ x) (le : w x ≤ w y) : w x < w y := by
  have h := spaced {y} (singleton_subset_iff.mpr hy) {x} (singleton_subset_iff.mpr hx)
    (by simpa using ne)
  simp only [mass,sum_singleton] at h
  rcases h with h|h <;> linarith

theorem peel (non : ∀ i ∈ S, 0 ≤ w i) (pos : 0 < d)
    (spaced : apart w S d) (hx : x ∈ S) (low : ∀ i ∈ S, w x ≤ w i)
    (cap : mass w S < ((2:ℝ)^S.card+1)*d) :
    apart w (S.erase x) (w x+d) ∧
    mass w (S.erase x) < ((2:ℝ)^(S.erase x).card+1)*(w x+d) := by
  have ge := least_slice non pos spaced hx
  have full : w x + mass w (S.erase x) = mass w S := add_sum_erase _ _ hx
  rw [←card_erase_add_one hx,pow_succ] at cap
  have scale := mul_le_mul_of_nonneg_left ge
    (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) (S.erase x).card)
  refine ⟨?_,by linarith⟩
  by_cases two : 2 ≤ S.card
  · have h := margins two non spaced hx low
    rw [←card_erase_add_one hx,pow_succ] at h
    exact remove_min spaced hx (by linarith)
  have nil : S.erase x = ∅ := Finset.card_eq_zero.mp (by have := card_erase_add_one hx;omega)
  intro A ha B hb diff
  rw [nil] at ha hb
  exact (diff ((by simpa using ha : A=∅).trans (by simpa using hb : B=∅).symm)).elim

end BinarySlices
