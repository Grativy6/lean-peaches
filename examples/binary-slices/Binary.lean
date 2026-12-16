import Peel

namespace BinarySlices
open Finset

variable {V : Type} {w : V → ℝ} {d : ℝ}

noncomputable def smaller (w : V → ℝ) (S : Finset V) (i : V) :=
  S.filter fun j => w j < w i

theorem peel_smaller [DecidableEq V] {S : Finset V} {x y : V}
    (hx : x ∈ S) (lt : w x < w y) :
    smaller w S y = insert x (smaller w (S.erase x) y) := by
  ext i
  by_cases h : i = x
  · simp [h,smaller,hx,lt]
  simp [smaller,h]

/-- Less than two spacings of unused range above the packing bound
forces every weight to exceed the sum of all smaller weights. -/
theorem near (S : Finset V) (non : ∀ i ∈ S, 0 ≤ w i) (pos : 0 < d)
    (spaced : apart w S d) (cap : mass w S < ((2:ℝ)^S.card+1)*d) :
    ∀ i ∈ S, mass w (smaller w S i) + d ≤ w i := by
  classical
  induction S using Finset.strongInductionOn generalizing d with
  | _ S ih =>
    intro y hy
    obtain ⟨x,hx,low⟩ := exists_min_image S w ⟨y,hy⟩
    by_cases eq : y = x
    · subst y
      have nil : smaller w S x = ∅ := by
        ext i
        simpa [smaller] using low i
      rw [nil]
      simpa [mass] using least_slice non pos spaced hx
    have lt := strict_weights pos spaced hx hy eq (low y hy)
    obtain ⟨sep,ceiling⟩ := peel non pos spaced hx low cap
    have next := ih _ (erase_ssubset hx) (fun i hi => non i (mem_of_mem_erase hi))
      (by linarith [non x hx] : 0 < w x+d) sep ceiling y (mem_erase.mpr ⟨eq,hy⟩)
    rw [peel_smaller hx lt]
    unfold mass at *
    rw [sum_insert (by simp [smaller])]
    linarith

/-- At equality each weight is determined by its rank. -/
theorem binary (S : Finset V) (non : ∀ i ∈ S, 0 ≤ w i) (pos : 0 < d)
    (spaced : apart w S d) (cap : mass w S = ((2:ℝ)^S.card-1)*d) :
    ∀ i ∈ S, w i = 2^(smaller w S i).card * d := by
  classical
  induction S using Finset.strongInductionOn generalizing d with
  | _ S ih =>
    intro y hy
    obtain ⟨x,hx,low⟩ := exists_min_image S w ⟨y,hy⟩
    have val : w x = d := by
      by_cases two : 2 ≤ S.card
      · linarith [margins two non spaced hx low,least_slice non pos spaced hx]
      have e : S = {x} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hx)
        (by rw [card_singleton];omega)).symm
      rw [e] at cap
      norm_num [mass] at cap
      exact cap
    by_cases eq : y = x
    · subst y
      have nil : smaller w S x = ∅ := by
        ext i
        simpa [smaller] using low i
      rw [nil]
      simpa using val
    have lt := strict_weights pos spaced hx hy eq (low y hy)
    have sep := (peel non pos spaced hx low (by linarith)).1
    have nextMass : mass w (S.erase x) = ((2:ℝ)^(S.erase x).card-1)*(2*d) := by
      have full : w x + mass w (S.erase x) = mass w S := add_sum_erase _ _ hx
      rw [←card_erase_add_one hx,pow_succ] at cap
      linarith
    rw [val,←two_mul] at sep
    have next := ih _ (erase_ssubset hx) (fun i hi => non i (mem_of_mem_erase hi))
      (by linarith : 0 < 2*d) sep nextMass y (mem_erase.mpr ⟨eq,hy⟩)
    rw [peel_smaller hx lt,card_insert_of_notMem (by simp [smaller]),pow_succ,mul_assoc]
    exact next

#print axioms binary
#print axioms near
end BinarySlices
