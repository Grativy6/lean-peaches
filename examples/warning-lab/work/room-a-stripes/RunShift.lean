import RunAddress

noncomputable section
namespace Stripes.Run
open Center Moments Finset

variable {a n p k b e N : ℕ}

theorem up_to (a : ℕ) (le : b ≤ k) :
    moment a b 1 = ∑ i ∈ (range (k+1)).erase a, (w b i:ℚ)/((a:ℚ)-i) := by
  simp only [moment,pow_one]
  apply sum_subset (erase_subset_erase _ (range_mono (by omega)))
  intro i hi out
  have above : b < i := by
    by_contra! small
    exact out (mem_erase.mpr ⟨(mem_erase.mp hi).1,mem_range_succ_iff.mpr small⟩)
  simp [w,Nat.choose_eq_zero_of_lt above]

theorem second_change (b : ℕ) (low : 1 ≤ e) (h : OrderTwo e (N:ℤ)) :
    Exact ((w (N+b) 2:ℚ)-w b 2) ((e:ℤ)+1) := by
  have step := of_order (special_change b low h)
  rw [Int.cast_sub,show ((2^1+(e-1):ℕ):ℤ)=(e:ℤ)+1 by omega] at step
  exact step

theorem Shape.change (g : Shape a n p) (b : ℕ) (low : 1 ≤ e) (h : OrderTwo e (N:ℤ)) :
    Exact (moment a (N+b) 1 - moment a b 1) ((e:ℤ)+1-p) := by
  have bit := h.lower
  have pos : 0 < N := Nat.pos_of_ne_zero (by exact_mod_cast h.ne_zero)
  have dv : 2^e ∣ N := by exact_mod_cast bit
  have two := Nat.pow_le_pow_right (by decide : 0<2) low
  have span := Nat.le_of_dvd pos dv
  have inside : 2 ∈ (range (N+b+1)).erase a :=
    mem_erase.mpr ⟨by have := g.size;omega,mem_range_succ_iff.mpr (by omega)⟩
  rw [up_to a (le_refl _),up_to a (show b ≤ N+b by omega),← sum_sub_distrib,
    ← add_sum_erase _ _ inside]
  apply Exact.add
  · rw [← sub_div,Nat.cast_ofNat]
    exact (second_change b low h).div g.two
  · apply High.sum
    intro j hj
    obtain ⟨diff,rest⟩ := mem_erase.mp hj
    rw [← sub_div]
    exact g.other_change (by omega) (by simpa) diff (mem_erase.mp rest).1

theorem Shape.comparison (g : Shape a n p) (le : b ≤ k) (same : b%2=k%2) :
    High (moment a k 1-moment a b 1) ((e:ℤ)+1-p) ↔ b%2^e=k%2^e := by
  rcases le.eq_or_lt with eq|lt
  · subst k
    simp [High]
  obtain ⟨u,ord⟩ := OrderTwo.exists_of_ne (show ((k-b:ℕ):ℤ)≠0 by omega)
  have even : 2 ∣ k-b := (Nat.modEq_iff_dvd' le).mp same
  have low : 1 ≤ u := ord.le (by rw [pow_one];exact_mod_cast even)
  have jump := g.change b low ord
  rw [Nat.sub_add_cancel le] at jump
  change _ ↔ b ≡ k [MOD 2^e]
  rw [Nat.modEq_iff_dvd' le]
  constructor
  · intro H
    have := jump.le H
    exact_mod_cast dvd_trans (pow_dvd_pow (2:ℤ) (by omega : e ≤ u)) ord.lower
  · intro dv
    have := ord.le (show (2:ℤ)^e ∣ ((k-b:ℕ):ℤ) by exact_mod_cast dv)
    exact jump.high.of_le (by omega)

theorem Shape.reflect (g : Shape a n p) (same : b%2=k%2) :
    High (moment a k 1-moment a b 1) ((e:ℤ)+1-p) ↔ b%2^e=k%2^e := by
  rcases le_total b k with le|le
  · exact g.comparison le same
  rw [eq_comm (a:=b%2^e),← g.comparison le same.symm]
  exact ⟨fun h => by simpa using h.neg,fun h => by simpa using h.neg⟩

end Stripes.Run
