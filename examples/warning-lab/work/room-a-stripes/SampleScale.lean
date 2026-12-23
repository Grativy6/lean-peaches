import CountBlocks

/- The length J of the shared sum is fixed by the width m.
   Its denominator estimates need only the size of the sample i. -/
noncomputable section
namespace Stripes.SquareTest
open Finset Center Slide Expansion
open Moments (high_int)
open Window.K (ways)

variable {i b s m t q a z u N j g J : ℕ}

theorem three_logs (j : ℕ) : 3 * Nat.log 2 j ≤ j+2 := by
  have lim (l : ℕ) : 3*l ≤ 2^l+2 := by
    induction l with
    | zero => decide
    | succ r ih =>
      by_cases small : r < 2
      · rcases (show r=0 ∨ r=1 by omega) with rfl|rfl <;> decide
      have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2 ≤ r)
      rw [pow_succ]
      omega
  by_cases eq : j=0
  · simp [eq]
  exact (lim _).trans (Nat.add_le_add_right (Nat.pow_log_le_self 2 eq) _)

theorem sample_room (low : 2 ≤ s) (index : i < 2^(s+1))
    (cost : q ≤ Nat.log 2 (max i j)) :
    q+2*Nat.log 2 j ≤ s+j ∧ 2*q+Nat.log 2 j ≤ 2*s+j := by
  rcases le_or_gt i j with le|gt
  · rw [max_eq_right le] at cost
    have := three_logs j
    omega
  rw [max_eq_left gt.le] at cost
  have := cost.trans_lt (Nat.log_lt_of_lt_pow (by omega) index)
  by_cases eq : j=0
  · simp [eq];omega
  have := Lift.log_bound (Nat.pos_of_ne_zero eq)
  omega

theorem Trace.distance (v : Trace m q b t a i z u) (low : 2 ≤ s)
    (base : 2^s ≤ i) (top : i < 2^(s+1)) :
    High ((a:ℚ)-i) ((m:ℤ)+↑(2^s:ℕ)) ∧ High ((a:ℚ)-i) ((m:ℤ)+i-(s+b:ℕ)) := by
  obtain ⟨l,d⟩ := OrderTwo.exists_of_ne (show (ways i b:ℤ)≠0 by
    exact_mod_cast (Window.K.positive _ _).ne')
  have cost : 2^l ∣ ways i b := by exact_mod_cast d.lower
  have hi := cheap v.small cost top
  have lo := stays_above v.small low base cost
  have w : Exact (ways i b:ℚ) l := by simpa using Run.of_order d
  have price := ((exact_two i).high.mul (exact_two m).high).mul (nat_high u)
  rw [← v.addressQ,mul_comm] at price
  have paid := (Moments.mul_scale w).mp price
  exact ⟨paid.of_le (by omega),paid.of_le (by omega)⟩

theorem sample_term (tiny : b ≤ 1) (start : i ≤ J) (small : J < 2^g)
    (low : 2 ≤ s) (index : i < 2^(s+1))
    (past : g ≤ m) (positive : 0 < N) (dv : 2^m ∣ N)
    (near : (2:ℤ)^m ∣ (a:ℤ)-i) (dist : High ((a:ℚ)-i) ((m:ℤ)+↑(2^s:ℕ)))
    (off : j ∈ (range (J+1)).erase i) :
    High ((w (N+b) j:ℚ)/((a:ℚ)-j)-(w b j:ℚ)/((i:ℚ)-j)-
      (N*(slopeWeight b j/((i:ℚ)-j))-((a:ℚ)-i)*((w b j:ℚ)/((i:ℚ)-j)^2)))
      (2*(m:ℤ)-s) := by
  obtain ⟨r,_,x,y⟩ := off_price start small past near off
  have n : High (N:ℚ) m := by
    rw [← Int.cast_natCast,high_int]
    exact_mod_cast dv
  have div : (2:ℤ)^r ∣ (i:ℤ)-j :=
    high_int.mp (by rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast];exact x.high)
  have size := index_bound (mem_erase.mp off).1.symm div
  obtain ⟨one,two⟩ := sample_room low index size
  have depth := Nat.mul_le_pow (by decide : 2 ≠ 1) s
  have term := (mem_range_succ_iff.mp (mem_erase.mp off).2).trans_lt small
  have first := (strong_weight tiny term past positive dv).div y
  have next : High (((a:ℚ)-i)*N*slopeWeight b j/(((a:ℚ)-j)*((i:ℚ)-j)))
      (2*(m:ℤ)-s) :=
    (((dist.mul n).mul (strong_slope tiny j)).div (y.mul x)).of_le (by omega)
  have last : High ((((a:ℚ)-i)^2*w b j)/(((a:ℚ)-j)*((i:ℚ)-j)^2)) (2*(m:ℤ)-s) := by
    by_cases live : j ≤ b
    · have full : max i j < 2^(s+1) := by omega
      have := size.trans_lt (Nat.log_lt_of_lt_pow (by
        have := (mem_erase.mp off).1;omega) full)
      rw [sq ((a:ℚ)-i)]
      exact (((dist.mul dist).mul (int_high _)).div (y.mul x.sq)).of_le (by omega)
    · simp [High,w,Nat.choose_eq_zero_of_lt (by omega : b < j)]
  rw [fractional_identity x.ne y.ne (by ring)]
  exact ((first.of_le (by omega)).sub next).add last

theorem Trace.sample_sum (v : Trace m q b t a i z u)
    (low : 2 ≤ s) (base : 2^s ≤ i) (top : i < 2^(s+1)) :
    High (regularError a b i (lastIndex m.log2) (2^m*t)) (2*(m:ℤ)-s) := by
  rw [regularError,rest,rest,velocity,pad v.new v.inside,mul_sum,mul_sum,
    ← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib]
  exact High.sum fun _ mem => sample_term v.small v.inside (cut_bound _) low top v.wide
    v.multiplier (dvd_mul_right _ _) v.gap (v.distance low base top).1 mem

end Stripes.SquareTest
