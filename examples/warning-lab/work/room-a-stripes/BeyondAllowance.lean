import SmallSlope
import StripeOrigin
import CentralDifference

/- A pole at a new sample would have to travel farther than
   the allowance itself. The second precision bound is essential. -/
namespace Stripes.Slide
open Window.K

variable {x y z w m n r i b j h a k : ℕ}

theorem escape (xy : 0 < x) (lt : x < y) (hi : y < 2^r) (paid : 2^m ∣ y)
    (live : 0 < w) (cost : w < 2^n) (le : w ≤ 2^i)
    (short : r+n ≤ h) (wide : r+r+n ≤ h+m)
    (test : (2:ℤ)^h ∣ (w:ℤ)*x-2^i*y) : False := by
  have small : w*x < 2^(n+r) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_le cost (lt.trans hi).le (Nat.two_pow_pos r)
  have top : m+i < n+r := by
    by_contra! high
    have sub := dvd_trans (pow_dvd_pow (2:ℤ) (show n+r ≤ h by omega)) test
    have right : (2:ℤ)^(n+r) ∣ 2^i*y := by
      apply dvd_trans (pow_dvd_pow _ (show n+r ≤ i+m by omega))
      rw [pow_add]
      exact mul_dvd_mul (dvd_refl _) (by exact_mod_cast paid)
    have left : 2^(n+r) ∣ w*x := by exact_mod_cast (dvd_sub_left right).mp sub
    exact (Nat.not_le.mpr small) (Nat.le_of_dvd (Nat.mul_pos live xy) left)
  have strict : w*x < 2^i*y :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ le) (Nat.mul_lt_mul_of_pos_left lt (Nat.two_pow_pos _))
  have target : 2^i*y < 2^h := by
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hi (Nat.two_pow_pos i))
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have p : ((w:ℤ)*x-2^i*y).natAbs < 2^h := by
    rw [← Nat.cast_mul,show (2:ℤ)^i=↑((2:ℕ)^i) by norm_cast,← Nat.cast_mul]
    omega
  have force := small_zero test p
  have eq : w*x=2^i*y := by exact_mod_cast sub_eq_zero.mp force
  omega

theorem row_size (le : b ≤ i) : ways i b ≤ 2^i := by
  suffices ∀ d : ℕ, ways i b ≤ ways i (b+d) by
    simpa [Nat.add_sub_of_le le,saturated i i le_rfl] using this (i-b)
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc,Lift.extra]
    exact ih.trans (Nat.le_add_right _ _)

theorem pole_exclusion (new : b < i) (above : i < a) (inside : a ≤ k)
    (cap : k < 2^r) (period : 2^m ∣ k-b) (price : ways i b < 2^n)
    (short : r+n ≤ h) (wide : r+r+n ≤ h+m) :
    ¬ (2:ℤ)^h ∣ (ways i b:ℤ)*((a:ℤ)-i)-2^i*((k:ℤ)-b) := by
  rw [← Nat.cast_sub above.le,← Nat.cast_sub (by omega : b ≤ k)]
  exact escape (by omega : 0 < a-i) (by omega) (by omega) period
    (Window.K.positive _ _) price (row_size new.le) short wide

end Stripes.Slide
