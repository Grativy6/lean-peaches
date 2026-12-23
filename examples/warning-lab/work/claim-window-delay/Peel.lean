import Split
import Mathlib.Tactic

noncomputable section
namespace Window.Delay
open Polynomial Stripes

theorem remove_odd {y : ℤ} (oy : ¬ 2∣y) {b : ℕ} {x : ℤ}
    (d : (2:ℤ)^b ∣ x*y) : (2:ℤ)^b ∣ x := by
  induction b generalizing x with
  | zero => simp
  | succ b ih =>
    have two : (2:ℤ)∣x*y := dvd_trans (dvd_pow_self _ (by omega : b+1≠0)) d
    obtain ⟨z,rfl⟩ := (Int.prime_two.dvd_or_dvd two).resolve_right oy
    rw [pow_succ',mul_assoc,Int.mul_dvd_mul_iff_left (by decide : (2:ℤ)≠0)] at d
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih d)

theorem constant_odd (P : ℤ[X]) (non : P.map red ≠ 0)
    (deg : (P.map red).natDegree=0) (x : ℤ) : ¬2 ∣ P.eval x := by
  have a := eq_C_of_natDegree_eq_zero deg
  have b : (P.map red).coeff 0 ≠ 0 :=
    fun eq => non (a.trans (by rw [eq,map_zero]))
  rw [←red_zero,←eval_map_apply,a,eval_C]
  exact b

-- Subtract the value at the next sample, then factor off its linear
-- term. The degree over the two-element field drops by exactly one.
theorem peel (P : ℤ[X]) {e : ℕ} (deg : (P.map red).natDegree=e+1) (x : ℤ) :
    ∃ Q : ℤ[X], P-C (P.eval x)=(X-C x)*Q ∧
      Q.map red ≠ 0 ∧ (Q.map red).natDegree=e := by
  have d : X-C x ∣ P-C (P.eval x) := dvd_iff_isRoot.mpr (by simp [IsRoot])
  obtain ⟨Q,h⟩ := d
  have q := congrArg (Polynomial.map red) h
  simp only [Polynomial.map_sub,Polynomial.map_C,Polynomial.map_mul,Polynomial.map_X] at q
  have p := congrArg Polynomial.natDegree q
  rw [natDegree_sub_C,deg] at p
  have nz : Q.map red ≠ 0 := by
    intro z
    rw [z,mul_zero,natDegree_zero] at p
    omega
  rw [natDegree_mul (monic_X_sub_C _).ne_zero nz,natDegree_X_sub_C] at p
  exact ⟨Q,h,nz,by omega⟩

end Window.Delay
