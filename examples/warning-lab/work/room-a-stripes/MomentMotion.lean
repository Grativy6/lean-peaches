import DominantTwo

noncomputable section
namespace Stripes.Reentry
open Center Density Frequency Moments Finset Run Seeds

variable {A a n p d m N k l b e y j t u q D B W : ℕ}

/-- The same estimate applies after a common translation that
    preserves all the denominator orders through the cutoff. -/
theorem Dominant.step (g : Dominant A p) (b : ℕ) (jump : OrderTwo e (N:ℤ))
    (pos : 1 ≤ e) (fit : 2 ≤ t) (z : ℚ)
    (two : Exact ((A:ℚ)+z-2) p)
    (stable : ∀ j ∈ Moments.outside A t, ∀ u : ℕ, Exact ((A:ℚ)-j) u →
      Exact ((A:ℚ)+z-j) u) :
    Exact (∑ j ∈ Moments.outside A t, (((w (N+b) j:ℚ)-w b j)/((A:ℚ)+z-j)))
      ((e:ℤ)+1-p) := by
  have inside : 2 ∈ Moments.outside A t :=
    mem_erase.mpr ⟨g.large.ne,mem_range_succ_iff.mpr fit⟩
  have dv : 2^e ∣ N := by exact_mod_cast jump.lower
  rw [← add_sum_erase _ _ inside]
  apply Exact.add
  · rw [Nat.cast_ofNat]
    exact (second_change b pos jump).div two
  apply High.sum
  intro j mem
  obtain ⟨diff,rest⟩ := mem_erase.mp mem
  have away := (mem_erase.mp rest).1
  obtain ⟨u,_,price⟩ := natural_difference away.symm
  have old := (g.other (show b ≤ N+b by omega) (by simpa : 2^e ∣ N+b-b)
    diff away).mul price.high
  rw [div_mul_cancel₀ _ price.ne] at old
  exact (old.div (stable _ rest u price)).of_le (by omega)

theorem Dominant.first (g : Dominant A p) (b : ℕ) (pos : 1 ≤ e)
    (jump : OrderTwo e (N:ℤ)) :
    Exact (moment A (N+b) 1-moment A b 1) ((e:ℤ)+1-p) := by
  have dv : 2^e ∣ N := by exact_mod_cast jump.lower
  have large := Nat.le_of_dvd (Nat.pos_of_ne_zero (by exact_mod_cast jump.ne_zero)) dv
  have fit := Nat.pow_le_pow_right (by decide : 0<2) pos
  have result := g.step b jump pos (by omega : 2 ≤ N+b) 0
    (by simpa using g.second) (fun _ _ _ h => by simpa using h)
  rw [up_to A (le_refl _),up_to A (show b ≤ N+b by omega),← sum_sub_distrib]
  simpa only [add_zero,sub_div,Moments.outside] using result

theorem Dominant.right (g : Dominant A p) (old : 4 ≤ D) (low : A < 2^D)
    (b : ℕ) (pos : 1 ≤ e) (jump : OrderTwo e (N:ℤ)) :
    Exact (rightSum (N+b) A D-rightSum b A D) ((e:ℤ)+1-p) := by
  have fit := tri_mono (by omega : 2 ≤ D+1)
  have min : tri 2=3 := by decide
  have stable (j : ℕ) (mem : j ∈ Moments.outside A (tri (D+1)))
      (u : ℕ) (price : Exact ((A:ℚ)-j) u) : Exact ((A:ℚ)+2^D-j) u := by
    obtain ⟨diff,inside⟩ := mem_erase.mp mem
    have small := (mem_range_succ_iff.mp inside).trans_lt (past_tri old)
    obtain ⟨v,le,h⟩ := natural_difference diff.symm
    have cap := Nat.log_lt_of_lt_pow (by have := g.large;omega : max A j ≠ 0) (max_lt low small)
    have := h.unique price
    exact moved_pole price (by omega)
  have two : 2 ∈ Moments.outside A (tri (D+1)) :=
    mem_erase.mpr ⟨g.large.ne,mem_range_succ_iff.mpr (by omega)⟩
  have power : Exact ((A:ℚ)+2^D-2) p := by
    simpa using stable 2 two p (by simpa using g.second)
  rw [rightSum,rightSum,← sum_sub_distrib]
  simpa only [sub_div] using g.step b jump pos (by omega) _ power stable

/-- A first-changing-bit law gives exact congruence tests for
    every requested precision at or above the starting width. -/
theorem compare_bits {F : ℕ → ℚ} {v : ℤ}
    (same : b%2^B=k%2^B) (le : b ≤ k)
    (step : ∀ i n : ℕ, B ≤ i → OrderTwo i (n:ℤ) → Exact (F (n+b)-F b) (v+i-B)) :
    High (F k-F b) (v+q) ↔ b%2^(B+q)=k%2^(B+q) := by
  rcases le.eq_or_lt with eq|lt
  · subst k;simp [High]
  obtain ⟨u,ord⟩ := OrderTwo.exists_of_ne (show ((k-b:ℕ):ℤ)≠0 by omega)
  have dv := (Nat.modEq_iff_dvd' le).mp (show b ≡ k [MOD 2^B] from same)
  have lower : B ≤ u := ord.le (by exact_mod_cast dv)
  have jump := step u (k-b) lower ord
  rw [Nat.sub_add_cancel le] at jump
  change _ ↔ b ≡ k [MOD 2^(B+q)]
  rw [Nat.modEq_iff_dvd' le]
  constructor
  · intro hit
    have := jump.le hit
    exact_mod_cast dvd_trans (pow_dvd_pow (2:ℤ) (by omega : B+q ≤ u)) ord.lower
  intro div
  have := ord.le (show (2:ℤ)^(B+q) ∣ ((k-b:ℕ):ℤ) by exact_mod_cast div)
  exact jump.high.of_le (by omega)

theorem Dominant.precision (g : Dominant A p) (same : b%2=k%2) (pos : 1 ≤ e) :
    High (moment A k 1-moment A b 1) ((e:ℤ)+1-p) ↔ b%2^e=k%2^e := by
  have ordered (x y : ℕ) (le : x ≤ y) (rem : x%2=y%2) :
      High (moment A y 1-moment A x 1) ((e:ℤ)+1-p) ↔ x%2^e=y%2^e := by
    have h := compare_bits (B:=1) (q:=e-1) (v:=2-(p:ℤ))
      (F:=fun a => moment A a 1) rem le (fun i n small jump => by
        simpa only [Nat.cast_one,show (2:ℤ)-p+i-1=(i:ℤ)+1-p by omega] using g.first x small jump)
    rwa [show 1+(e-1)=e by omega,show (2:ℤ)-p+((e-1:ℕ):ℤ)=e+1-(p:ℤ) by omega] at h
  rcases le_total b k with le|le
  · exact ordered b k le same
  rw [eq_comm (a:=b%2^e),← ordered k b le same.symm]
  exact ⟨fun h => by simpa using h.neg,fun h => by simpa using h.neg⟩

end Stripes.Reentry
