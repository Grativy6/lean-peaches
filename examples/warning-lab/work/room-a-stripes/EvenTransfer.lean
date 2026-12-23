import SevenSeed

/- Keep the earlier fourth-order calculation on the odd neighbour.
   This identity changes the allowance by one at the very same cut. -/
noncomputable section
namespace Stripes.Left
open Seven Center SquareTest Slide Finset

variable {m n z i J x : ℕ}

theorem consecutive (top : J ≤ n) (far : J < x) :
    ((n:ℚ)+1)*shortMoment n x J =
    ((n:ℚ)+1-x)*shortMoment (n+1) x J + bulk (n+1) J := by
  rw [shortMoment,shortMoment,bulk,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j mem
  have le := (mem_range_succ_iff.mp mem).trans top
  have ne : (x:ℚ)-j ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast ((mem_range_succ_iff.mp mem).trans_lt far).ne')
  have eq := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_mul_succ_eq n j)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : j ≤ n+1)] at eq
  rw [w,w]
  push_cast at eq ⊢
  field_simp
  linear_combination eq

def gain (n z i : ℕ) : ℚ := (n:ℚ)+1-(z+i)
def starter (n z i : ℕ) : ℚ := bottom z i - gain n z i *
    (upper n z i + drift n z i*(z*quad n z))

theorem gain_whole (n z i : ℕ) : High (gain n z i) 0 := by
  rw [gain]
  exact ((nat_high n).add one_exact.high).sub ((nat_high z).add (nat_high i))

theorem opening (late : 28 ≤ m) (pay : 2^m ∣ n) (near : High (z:ℚ) ((m:ℤ)+4))
    (pos : 0 < n) (live : 0 < z) (span : 5*m ≤ J)
    (top : J < 2^m) (endAt : J ≤ n+1) :
    High (initialError n z J - z*quad n z) (3*(m:ℤ)+10) := by
  have start := calibrated late pay near pos live (by omega : 4*m ≤ J+7) top endAt
  convert start using 1
  rw [initialError,upper]
  ring

theorem transfer (late : 28 ≤ m) (odd : Odd (n+1))
    (near : High (z:ℚ) ((m:ℤ)+4)) (span : 5*m ≤ J)
    (above : J < z) (small : J+i ≤ n) :
    High (((n:ℚ)+1)*(bottom z i*shortMoment n (z+i) (J+i)) -
      gain n z i * (bottom z i*shortMoment (n+1) (z+i) (J+i)) + bottom z i)
      (4*(m:ℤ)+21) := by
  have tail := bulk_tail (show J+i ≤ n+1 by omega)
  rw [bulk_full,Odd.neg_one_pow odd] at tail
  have delta := ((bottom_high near i).mul tail).neg
  rw [← mul_assoc,mul_comm ((n:ℚ)+1),mul_assoc,consecutive small (by omega)]
  convert delta.of_le (by omega : 4*(m:ℤ)+21 ≤ m+4+↑(J+i+1:ℕ)) using 1
  unfold gain
  push_cast
  ring

theorem compare (late : 28 ≤ m) (pay : 2^m ∣ n) (odd : Odd (n+1))
    (near : High (z:ℚ) ((m:ℤ)+4)) (span : 5*m ≤ J)
    (above : J < z) (small : J+i ≤ n) (top : J < 2^m)
    {h : ℤ} (aim : h ≤ 4*(m:ℤ)+21)
    (base : High (gain n z i) 1) (power : High (gain n z i * drift n z i) (h-(3*m+10))) :
    High (((n:ℚ)+1)*(bottom z i*shortMoment n (z+i) (J+i)) + starter n z i) h := by
  have a := transfer late odd near span above small
  have b := fourth_walk late odd near span above (by omega : J+i ≤ n+1)
  have c := opening late pay near (by omega) (by omega) span top (by omega)
  have mid := base.mul b
  have first := power.mul c
  convert ((a.of_le aim).add (mid.of_le (by omega))).add (first.of_le (by omega)) using 1
  unfold starter
  ring

end Stripes.Left
