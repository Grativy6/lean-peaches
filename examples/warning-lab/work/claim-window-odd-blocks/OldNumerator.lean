import Depth

noncomputable section
namespace Window.Block
open Finset Window.K Window.Warning

theorem trailing_of_depth {n e : ℕ} (h : HasDepth n e) : n.trailingZeros = e := by
  obtain ⟨w,hw,rfl⟩ := depth_form h
  clear h
  have pos : 0 < w := by have := Nat.odd_iff.mp hw;omega
  induction e with
  | zero => rw [Nat.pow_zero,Nat.one_mul,Nat.trailingZeros_eq_zero_of_mod_eq (Nat.odd_iff.mp hw)]
  | succ e ih =>
    rw [Nat.pow_succ',Nat.mul_assoc,Nat.trailingZeros_two_mul
      (Nat.ne_of_gt (Nat.mul_pos (Nat.two_pow_pos _) pos)),ih]

theorem true_depth {n : ℕ} (h : 0 < n) : HasDepth n n.trailingZeros := by
  obtain ⟨t,ht⟩ := depth_exists _ h
  rwa [trailing_of_depth ht]

theorem reading_depth (n m : ℕ)
    (size : 2*m+1 < 2^(n+1).trailingZeros)
    (high : (m+1).trailingZeros+3 ≤ (n+1).trailingZeros) :
    (ways n (2*m+1)).trailingZeros = (n+1).trailingZeros+2*(m+1).trailingZeros :=
  trailing_of_depth (count_depth n m _ _ (true_depth (Nat.succ_pos _))
    (true_depth (Nat.succ_pos _)) size high)

theorem run_nil (r : ℕ) : run 0 0 r = 1 := by
  unfold run
  apply Finset.prod_eq_one
  intro i _
  have e : part (0:R) (0+(i+1)) = 0 := by
    apply mul_left_cancel₀ (show ((0+(i+1):ℕ):R) ≠ 0 by norm_cast)
    rw [part_mul (dvd_zero _),mul_zero]
  rw [Nat.cast_zero,e,sub_zero]

-- Tie the odd harmonic sum to the original recursive integer numerator.
theorem harmonic_meter (m : ℕ) :
    (Odd.total m:R) = (Odd.denom m:R)*meter 0 (m+1) := by
  induction m with
  | zero =>
    have z : reciprocal 0 = 1 := by simpa [O] using odd_inv 0
    simp [Odd.total,Odd.weighted,Odd.denom,meter,z,run_nil]
  | succ m ih =>
    unfold Odd.total at *
    rw [Odd.weighted,Odd.denom]
    push_cast
    rw [ih,meter,meter,sum_range_succ _ (m+1),run_nil,mul_one]
    have h := odd_inv (m+1)
    unfold O at h
    push_cast at h
    linear_combination -(Odd.denom m:R)*h

theorem odd_denom (m : ℕ) : Odd (Odd.denom m) := by
  induction m with
  | zero => exact ⟨0,rfl⟩
  | succ m ih =>
    rw [Odd.denom]
    exact Odd.mul (show Odd (2*m+3) from ⟨m+1,by omega⟩) ih

theorem numerator_depth (m : ℕ) :
    HasDepth (Odd.total m) (2*(m+1).trailingZeros) := by
  let t := (m+1).trailingZeros
  obtain ⟨w,odd,hw⟩ := depth_form (true_depth (Nat.succ_pos m))
  let u := (m+1).log2+t+3
  have cap : 2*(2^t*w) ≤ 2^u := by
    rw [show 2^t*w=m+1 from hw.symm]
    have h : m+1 ≤ 2^((m+1).log2+1) := Nat.le_of_lt Nat.lt_log2_self
    rw [show u = ((m+1).log2+t+2)+1 from rfl,Nat.pow_succ']
    exact Nat.mul_le_mul_left _ (h.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  obtain ⟨z,hz,eq⟩ := meter_normal 0 u t w (dvd_zero _) (by unfold u;omega) cap odd
  apply depth_of_form ((One.ofOdd (odd_denom m)).mul hz)
  rw [show 2^t*w=m+1 from hw.symm] at eq
  rw [harmonic_meter,eq]
  unfold t
  ring

theorem old_price (m : ℕ) :
    Odd.depth m = (2*m).log2 + 2*(m+1).trailingZeros :=
  congrArg ((2*m).log2+·) (trailing_of_depth (numerator_depth m))

end Window.Block
