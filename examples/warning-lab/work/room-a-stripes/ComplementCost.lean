import ReflectionBase
import MirrorPrecision
import SampleFloor

noncomputable section
namespace Stripes.Reflection
open Density Polynomial

variable {a k l m e z : ℕ}

def multiplier (a : ℕ) := vf a + vf (a+1)
def regular (a : ℕ) := Mirror.regularPoly a (a+1) a

theorem price (inside : a+1 ≤ k%2^(e+1)) (i : ℕ) (le : i ≤ a) :
    ¬(2:ℤ)^(e+1) ∣ (k:ℤ)-i := by
  intro dv
  have eq : i ≡ k [MOD 2^(e+1)] := Nat.modEq_iff_dvd.mpr (by simpa using dv)
  have bound := Nat.mod_lt k (Nat.two_pow_pos (e+1))
  unfold Nat.ModEq at eq
  rw [Nat.mod_eq_of_lt (by omega : i<2^(e+1))] at eq
  omega

theorem falling_paid (le : a+1 ≤ k) :
    (2:ℤ)^(vf (a+1)+(k.choose (a+1)).factorization 2) ∣ (base a).eval (k:ℤ) := by
  have bin : (2:ℤ)^((k.choose (a+1)).factorization 2) ∣ (k.choose (a+1):ℤ) := by
    exact_mod_cast (Nat.prime_two.pow_dvd_iff_le_factorization
      (Nat.choose_pos le).ne').mpr le_rfl
  rw [Mirror.base_eval,pow_add,mul_comm (k.choose (a+1):ℤ)]
  exact mul_dvd_mul (factorial_order _).lower bin

/-- The derivative in the complement formula removes one factor.
    Its price is bounded using the actual low allowance word. -/
theorem correction (even : 2 ∣ a+1) (inside : a+1 ≤ k%2^(e+1))
    (room : e+z ≤ a+1+(k.choose (a+1)).factorization 2) :
    (2:ℤ)^(multiplier a+z) ∣
      (regular a).eval ((a:ℤ)-k)-(regular a).eval (k:ℤ) := by
  have le := inside.trans (Nat.mod_le _ _)
  have h := Mirror.correction (price inside) (falling_paid le)
  rw [Even.neg_one_pow (even_iff_two_dvd.mpr even),one_mul] at h
  apply (OrderTwo.pow e).cancel_lower
  apply dvd_trans _ h
  have m := mul_dvd_mul (factorial_order a).lower
    (dvd_refl ((2:ℤ)^(vf (a+1)+(k.choose (a+1)).factorization 2+(a+1))))
  rw [← pow_add] at m
  exact dvd_trans (pow_dvd_pow _ (by unfold multiplier;omega)) m

theorem Paired.regular_change (pair : Paired (a+1) m k l)
    (even : 2 ∣ a+1) (inside : a+1 ≤ k%2^(e+1))
    (room : e+z ≤ a+1+(k.choose (a+1)).factorization 2)
    (enough : multiplier a+z ≤ m) :
    (2:ℤ)^(multiplier a+z) ∣ (regular a).eval (l:ℤ)-(regular a).eval (k:ℤ) := by
  have step := dvd_trans (pow_dvd_pow (2:ℤ) enough) (pair.polynomial (regular a))
  simpa using dvd_add step (correction even inside room)

theorem Paired.constant_change (pair : Paired (a+1) m k l)
    (even : 2 ∣ a+1) (enough : vf (a+1)+z ≤ m) :
    (2:ℤ)^z ∣ w l (a+1)-w k (a+1) := by
  have align (y : ℕ) :
      ((a+1).factorial:ℤ)*w y (a+1) = (-2:ℤ)^(a+1)*(base a).eval (y:ℤ) := by
    rw [Mirror.base_eval,w]
    ring
  apply (factorial_order (a+1)).cancel_lower
  rw [mul_sub,align,align,← mul_sub]
  exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow _ enough) (pair.product even)) _

end Stripes.Reflection
