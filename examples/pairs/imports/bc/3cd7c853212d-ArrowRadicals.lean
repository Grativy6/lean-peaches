import Sideways
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.IntervalCases

/- Independence of 1, √5, √2, √10 by an integer descent. -/
namespace FourNumbers

noncomputable def v (a b c d : ℤ) : ℝ :=
  a + b*Real.sqrt 5 + c*Real.sqrt 2 + d*Real.sqrt 5*Real.sqrt 2

def test (a b c d : ℤ) :=
  (a^2+5*b^2-2*c^2-10*d^2)^2 - 5*(2*a*b-4*c*d)^2

theorem extract (a b c d : ℤ) (H : v a b c d=0) : test a b c d=0 := by
  have h : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have g : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have e : (a:ℝ)+b*Real.sqrt 5 = -(((c:ℝ)+d*Real.sqrt 5)*Real.sqrt 2) := by
    unfold v at H
    linear_combination H
  have m := congrArg (fun t : ℝ => t^2) e

  rw [neg_sq,mul_pow,g] at m
  have E : ((a:ℝ)^2+5*b^2-2*c^2-10*d^2) = -(2*a*b-4*c*d)*Real.sqrt 5 := by
    linear_combination m - ((b:ℝ)^2-2*d^2)*h
  have u := congrArg (fun t : ℝ => t^2) E

  rw [mul_pow,neg_sq,h,mul_comm _ (5:ℝ)] at u
  unfold test
  apply Int.cast_injective (α:=ℝ)
  push_cast
  linear_combination u

theorem residues (x y : ℤ) (H : (x^2-2*y^2)^2%5=0) : 5∣x ∧ 5∣y := by
  have h : ((x%5)^2-2*(y%5)^2)^2%5=0 := by
    rw [←H]
    have E : (x%5)^2-2*(y%5)^2 ≡ x^2-2*y^2 [ZMOD 5] :=
      (Int.mod_modEq x 5).pow 2 |>.sub (((Int.mod_modEq y 5).pow 2).mul_left 2)
    exact E.pow 2
  rw [Int.dvd_iff_emod_eq_zero,Int.dvd_iff_emod_eq_zero]
  generalize hx : x%5=u at *
  generalize hy : y%5=z at *
  have U : 0≤u := by omega
  have V : u<5 := by omega
  have W : 0≤z := by omega
  have Z : z<5 := by omega
  interval_cases u <;> interval_cases z <;> norm_num at h
  norm_num

theorem down (a b c d : ℤ) (H : test a b c d=0) : 5∣a ∧ 5∣c := by
  unfold test at H
  apply residues
  rw [←Int.dvd_iff_emod_eq_zero]
  refine ⟨(2*a*b-4*c*d)^2-(b^2-2*d^2)*(2*(a^2-2*c^2)+5*(b^2-2*d^2)),?_⟩
  linear_combination H

theorem forced (a b c d : ℤ) : test a b c d=0 → a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  intro H
  by_cases done : a=0 ∧ b=0 ∧ c=0 ∧ d=0
  · exact done
  obtain ⟨⟨x,X⟩,⟨z,Z⟩⟩ := down a b c d H
  subst a c
  have Q : test b x d z=0 := by
    unfold test at *
    apply mul_left_cancel₀ (by decide : (25:ℤ) ≠ 0)
    linear_combination H
  obtain ⟨⟨y,Y⟩,⟨w,W⟩⟩ := down b x d z Q
  subst b d
  have R : test x y z w=0 := by
    unfold test at *
    apply mul_left_cancel₀ (by decide : (25:ℤ) ≠ 0)
    linear_combination Q
  obtain ⟨rfl,rfl,rfl,rfl⟩ := forced x y z w R
  norm_num
termination_by a.natAbs+b.natAbs+c.natAbs+d.natAbs
decreasing_by omega

theorem free (a b c d : ℤ) (H : v a b c d=0) : a=0 ∧ b=0 ∧ c=0 ∧ d=0 :=
  forced a b c d (extract _ _ _ _ H)
end FourNumbers
