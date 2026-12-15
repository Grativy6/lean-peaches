import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-! Conditional normalized comparison for the pressure and turn problem.
The derivations of the pressure residual, kernels and tail are in the note. -/
noncomputable section
namespace RingLab.Paired
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem estimate (L X : E) (price : ‖X‖^2 ≤ 0.000030) :
    ⟪L,X⟫^2 ≤ ‖L‖^2 * 0.000030 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm L X) 2
  rw [sq_abs,mul_pow] at h
  exact h.trans (mul_le_mul_of_nonneg_left price (sq_nonneg _))

/-- The same residual is used at radius 2 and at the competitor. The
nonnegative overlap can only lower the price of their difference. -/
theorem close {L K X : E} {a : ℝ} (price : ‖X‖^2 ≤ 0.000030)
    (two : ‖L‖^2 ≤ 21.747*0.17) (other : ‖K‖^2 ≤ 21.747*36)
    (overlap : 0 ≤ ⟪L,K⟫) (ref : 0 ≤ a) (outer : a ≤ 0.803) :
    |a - ⟪K,X⟫| < 1 - ⟪L,X⟫ := by
  have minus := estimate (L-K) X price
  have plus := estimate (L+K) X price
  have sq := sq_nonneg ‖L-K‖
  rw [norm_sub_sq_real] at sq
  rw [inner_sub_left,norm_sub_sq_real] at minus
  rw [inner_add_left,norm_add_sq_real] at plus
  have m : ⟪L,X⟫ - ⟪K,X⟫ < 0.154 := by
    by_contra! bad
    have t := pow_le_pow_left₀ (by norm_num) bad 2
    linarith only [t,minus,two,other,overlap]
  have p : ⟪L,X⟫ + ⟪K,X⟫ < 0.218 := by
    by_contra! bad
    have t := pow_le_pow_left₀ (by norm_num) bad 2
    linarith only [t,plus,two,other,sq]
  exact abs_lt.mpr ⟨by linarith only [ref,p],by linarith only [outer,m]⟩

/-- Subtract the unit reference direction. Its residual component is
already controlled from above by the signed turn. -/
theorem center {L B X : E} (price : ‖X‖^2 ≤ 0.000030)
    (two : ‖L‖^2 ≤ 21.747*0.17) (unit : ‖B‖^2 = 1)
    (hit : ⟪L,B⟫ = 1) (turn : ⟪B,X⟫ ≤ 0.000015) :
    0.99095 < 1 - ⟪L,X⟫ := by
  have h := estimate (L-B) X price
  rw [inner_sub_left,norm_sub_sq_real,hit,unit] at h
  by_contra! bad
  have d : 0.009035 ≤ ⟪L,X⟫ - ⟪B,X⟫ := by linarith only [bad,turn]
  linarith only [pow_le_pow_left₀ (by norm_num) d 2,h,two]

theorem distant {a e v : ℝ} {n : ℕ} (count : n ≤ 1504)
    (profile : e^2 ≤ 21.747*(n+1:ℝ)*0.000030)
    (faded : |a| ≤ 0.000001) (inside : 0.99095 < v) : |a-e| < v := by
  have h : (n:ℝ) ≤ 1504 := by exact_mod_cast count
  have b : |e| < 0.99090 := by
    rw [← sq_lt_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 0.99090),sq_abs]
    linarith only [profile,h]
  exact (abs_sub _ _).trans_lt (by linarith only [faded,inside,b])

theorem edge_change {L K X : E} (price : ‖X‖^2 ≤ 0.000030)
    (overlap : ‖L - K‖^2 ≤ 21.747*0.04866) :
    |⟪L,X⟫ - ⟪K,X⟫| < 0.00564 := by
  have h := estimate (L-K) X price
  rw [inner_sub_left] at h
  rw [← sq_lt_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 0.00564),sq_abs]
  linarith only [overlap,h]

#print axioms estimate
#print axioms close
#print axioms center
#print axioms distant
#print axioms edge_change
end RingLab.Paired
