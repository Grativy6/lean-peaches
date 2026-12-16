import PrimeReading

/-! A dominant last weight cuts the possible prefix totals down to two. -/
namespace BinarySlices
open Finset

variable {V : Type} {S : Finset V} {w : V → ℝ}

theorem mass_mono (non : ∀ i ∈ S, 0 ≤ w i) {A : Finset V} (sub : A ⊆ S) :
    mass w A ≤ mass w S := sum_le_sum_of_subset_of_nonneg sub (fun i h _ => non i h)

theorem no_half (sep : apart w S 1) (live : S.Nonempty) {x : ℝ} (half : x+x = mass w S) :
    x ∉ spectrum w S := by
  intro mem
  exact paired live one_pos sep mem (by linarith)

theorem no_new_below [DecidableEq V] (non : ∀ i ∈ S, 0 ≤ w i) {j : V}
    {x : ℝ} (small : x < w j) (miss : x ∉ spectrum w (S.erase j)) :
    x ∉ spectrum w S := by
  intro hit
  obtain ⟨A,sub,e⟩ := attained.mp hit
  have out : j ∉ A := by
    intro yes
    have h : w j ≤ mass w A := single_le_sum (f:=w) (fun i hi => non _ (sub hi)) yes
    exact small.not_ge (h.trans_eq e)
  exact miss (attained.mpr ⟨A,fun i hi =>
    mem_erase.mpr ⟨fun a => out (a ▸ hi),sub hi⟩,e⟩)

theorem dominant_hole {n : ℕ} (size : S.card = n+2)
    (non : ∀ i ∈ S, 0 ≤ w i) (sep : apart w S 1)
    (sum : mass w S = (2:ℝ)^(n+2)+1) (dom : dominates w S 1) :
    (2:ℝ)^(n+1) ∉ spectrum w S ∨ (2:ℝ)^n ∉ spectrum w S := by
  classical
  obtain ⟨j,hj,big⟩ := exists_max_image S w (card_pos.mp (by omega))
  have eq : smaller w S j = S.erase j := by
    ext i
    rw [smaller,mem_filter,mem_erase]
    exact ⟨fun h => ⟨fun b => (ne_of_lt h.2) (congrArg _ b),h.1⟩,fun h =>
      ⟨h.2,strict_weights one_pos sep h.2 hj (Ne.symm h.1) (big i h.2)⟩⟩
  have step := dom j hj
  rw [eq] at step
  have total : w j + mass w (S.erase j) = mass w S := add_sum_erase _ _ hj
  have sub : S.erase j ⊆ S := erase_subset ..
  have len : (S.erase j).card = n+1 := by rw [card_erase_of_mem hj,size];omega
  have before : apart w (S.erase j) 1 := fun _ a _ b => sep _ (a.trans sub) _ (b.trans sub)
  rw [pow_succ _ (n+1)] at sum
  have upper : mass w (S.erase j) ≤ (2:ℝ)^(n+1) := by linarith
  rcases lt_or_eq_of_le upper with less|same
  · left
    apply no_new_below non (j:=j) (by linarith)
    intro hit
    obtain ⟨A,ha,read⟩ := attained.mp hit
    have floor := mass_mono (fun i hi => non _ (sub hi)) ha
    linarith
  right
  have half : (2:ℝ)^n+2^n = mass w (S.erase j) := by
    rw [same,pow_succ]
    ring
  have pos : 0 < (2:ℝ)^n := pow_pos (by norm_num) _
  exact no_new_below non (by linarith : (2:ℝ)^n < w j)
    (no_half before (card_pos.mp (by omega)) half)

end BinarySlices
