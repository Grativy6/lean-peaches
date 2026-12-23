import Repeated
import Mathlib.Data.Nat.Choose.Factorization

noncomputable section
namespace Window.Settling
open Polynomial Finset Window.K

theorem single_factor {k p : ℕ} (hp : p.Prime) (le : p ≤ k) (lt : k < 2*p) :
    ¬ p^2 ∣ k.factorial := by
  have small : k < p^2 := by nlinarith [hp.two_le]
  have h := Nat.factorization_factorial hp
    (Nat.log_lt_of_lt_pow (by have := hp.pos;omega : k ≠ 0) small)
  have pair : Finset.Ico 1 2 = ({1} : Finset ℕ) := by decide
  rw [pair,sum_singleton,pow_one] at h
  rw [hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero k),h,not_le,
    Nat.div_lt_iff_lt_mul hp.pos]
  exact lt

theorem root_free {k p : ℕ} (hp : p.Prime) (odd : 2<p)
    (le : p ≤ k) (lt : k < 2*p) {g : ℤ[X]} (factor : g^2 ∣ cleared k)
    (x : ZMod p) : (reduce p g).eval x ≠ 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let n := x.val
  have bound : n < p := x.val_lt
  have cast : Int.castRingHom (ZMod p) (n:ℤ) = x := by
    rw [map_natCast]
    exact ZMod.natCast_zmod_val _
  intro zero
  have divides : (p:ℤ) ∣ g.eval (n:ℤ) := by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
    change Int.castRingHom (ZMod p) (g.eval (n:ℤ)) = 0
    rwa [←eval_map_apply,cast]
  have hit : (p:ℤ)^2 ∣ (cleared k).eval (n:ℤ) := by
    refine dvd_trans (pow_dvd_pow_of_dvd divides 2) ?_
    obtain ⟨z,hz⟩ := factor
    rw [hz,eval_mul,eval_pow]
    exact dvd_mul_right _ _
  rw [cleared_at,saturated n k (by omega)] at hit
  have num : p^2 ∣ k.factorial*2^n := by exact_mod_cast hit
  have cop : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr
    (fun d => odd.not_ge (Nat.le_of_dvd (by decide) d))
  exact single_factor hp le lt (((cop.pow_left 2).pow_right n).dvd_mul_right.mp num)

theorem linear_coprime {p : ℕ} [Fact p.Prime] (g : (ZMod p)[X]) (x : ZMod p)
    (miss : g.eval x ≠ 0) : IsCoprime g (X-C x) := by
  obtain ⟨r,h⟩ := (show X-C x ∣ g-C (g.eval x) from X_sub_C_dvd_sub_C_eval)
  let c := C (g.eval x)⁻¹
  refine ⟨c,-c*r,?_⟩
  have u : c*C (g.eval x)=1 := by rw [show c=C (g.eval x)⁻¹ from rfl,←map_mul,inv_mul_cancel₀ miss,map_one]
  linear_combination c*h + u

theorem small_square {p h : ℕ} (hp : p.Prime) (odd : 2<p) (lt : h < p) {g : ℤ[X]}
    (dv : g^2 ∣ cleared (p+h)) :
    (reduce p g)^2 ∣ reduce p (cleared h) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have mapped := Polynomial.map_dvd (Int.castRingHom (ZMod p)) dv
  rw [Polynomial.map_pow] at mapped
  change (reduce p g)^2 ∣ reduce p (cleared (p+h)) at mapped
  rw [(mod_split p h hp.pos).2] at mapped
  have away : IsCoprime (reduce p g) (reduce p (falling p)) := by
    unfold reduce
    rw [mod_falling]
    exact IsCoprime.prod_right (fun i _ => linear_coprime _ _
      (root_free hp odd (by omega) (by omega) dv _))
  exact away.pow_left.dvd_of_dvd_mul_left mapped

end Window.Settling
