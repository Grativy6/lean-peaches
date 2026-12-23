import LowWindow
import At138

noncomputable section
namespace Stripes.Lifted
open Center Density Frequency Finset Run Seeds Reentry Moments Window.Settling

variable {A a n b x y k l z e m q i j r u C D W : ℕ} {β : ℤ}

/-- Keep the last 40 digits of a short address. Prepend any
    nonnegative number of consecutive ones. -/
def headAt (a n : ℕ) := 2^n-2^40+a

structure Prefix (A a n : ℕ) : Prop where
  old : 40 ≤ n
  base : a=138 ∨ a=394 ∨ a=650
  eq : A=headAt a n

theorem Prefix.limits (p : Prefix A a n) :
    138 ≤ a ∧ a ≤ 650 ∧ a ≤ A ∧ A < 2^n ∧ A+2^40=2^n+a := by
  have h := Nat.pow_le_pow_right (by decide : 0<2) p.old
  have := p.base
  rw [p.eq,headAt]
  omega

theorem Prefix.form (p : Prefix A a n) :
    ∃ z, (A:ℚ)=(a:ℚ)+2^40*(z:ℕ) ∧ A=a+2^40*z := by
  have le := p.limits
  have eq : 2^n=2^40*2^(n-40) := by rw [← pow_add,Nat.add_sub_of_le p.old]
  have fact : A=a+2^40*(2^(n-40)-1) := by
    rw [Nat.mul_sub,mul_one,← eq];omega
  exact ⟨_,by exact_mod_cast fact,fact⟩

theorem Prefix.center (p : Prefix A a n) (different : A ≠ a) :
    Exact ((A:ℚ)-a) 40 := by
  have gt : 40 < n := by
    have := p.old
    by_contra! bad
    have := p.eq
    rw [show n=40 by omega,headAt] at this
    omega
  have eq : (A:ℤ)-a= -(2:ℤ)^40+(2:ℤ)^n := by
    have h := congrArg (Nat.cast : ℕ → ℤ) p.limits.2.2.2.2
    push_cast at h
    omega
  have h : OrderTwo 40 ((A:ℤ)-a) := by
    rw [eq]
    exact (OrderTwo.pow 40).neg.add (pow_dvd_pow _ gt)
  simpa using of_order h

theorem Prefix.shift (p : Prefix A a n) (small : u < 40) (h : Exact ((a:ℚ)-j) u) :
    Exact ((A:ℚ)-j) u := by
  obtain ⟨z,eq,_⟩ := p.form
  rw [eq]
  exact Stripes.Continue.shifted h small z

theorem Prefix.short_order (p : Prefix A a n) (lt : j < 27) :
    ∃ u : ℕ, u ≤ 9 ∧ Exact ((a:ℚ)-j) u ∧ Exact ((A:ℚ)-j) u := by
  have m := p.limits
  obtain ⟨u,le,price⟩ := natural_difference (by omega : a ≠ j)
  have := Nat.log_lt_of_lt_pow (by omega : max a j ≠ 0) (by omega : max a j < 2^10)
  exact ⟨u,by omega,price,p.shift (by omega) price⟩

/-- Above the retained word the only exceptional denominator is
    at a itself. Every other small j misses the upper half-period. -/
theorem Prefix.other (p : Prefix A a n) (diff : j ≠ a)
    (price : Exact ((A:ℚ)-j) u) : u ≤ 9 ∨ u ≤ Nat.log 2 j+1 := by
  have size := p.limits
  have modEq : j ≡ A [MOD 2^u] := by
    apply Nat.modEq_iff_dvd.mpr
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact high_int.mp (by simpa using price.high)
  by_contra! bad
  have small := Nat.lt_pow_of_log_lt (by decide : 1 < 2)
    (by omega : Nat.log 2 j < u-1)
  have bound := Nat.lt_pow_of_log_lt (by decide : 1 < 2)
    (by omega : Nat.log 2 j < u)
  have m := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 10 ≤ u)
  by_cases early : u ≤ 40
  · obtain ⟨z,_,eq⟩ := p.form
    rw [eq] at modEq
    have dv : 2^u ∣ 2^40*z := dvd_mul_of_dvd_left (pow_dvd_pow 2 early) _
    have same : j ≡ a [MOD 2^u] := modEq.trans
      (by simpa using (Nat.modEq_zero_iff_dvd.mpr dv).add_left a)
    exact diff (same.eq_of_lt_of_lt bound (by omega))
  by_cases late : n ≤ u
  · have lt := size.2.2.2.1.trans_le (Nat.pow_le_pow_right (by decide) late)
    exact price.ne (by rw [modEq.eq_of_lt_of_lt bound lt];simp)
  have rem : j+2^40 ≡ a [MOD 2^u] := by
    have h := modEq.add_right (2^40)
    rw [size.2.2.2.2] at h
    exact h.trans (by simpa using
      (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 (by omega : u ≤ n))).add_right a)
  have left := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 40 ≤ u-1)
  have top : 2^u=2^(u-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  have := rem.eq_of_lt_of_lt (by omega) (by omega)
  omega

end Stripes.Lifted
