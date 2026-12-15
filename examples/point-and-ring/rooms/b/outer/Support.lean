import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-! An exclusion test for a candidate violating an amplitude comparison
or a derivative sign. The coefficients and the candidate are real. -/
noncomputable section
namespace RingLab.Outside
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem support {L Q X : E} {g : ℝ}
    (pos : 0 < ⟪L,Q⟫) (gap : g*‖Q‖^2 < ⟪L,Q⟫^2)
    (bad : ⟪Q,X⟫ ≤ 0) (good : 0 < ⟪L,X⟫) :
    ⟪L,X⟫^2 < (‖L‖^2-g)*‖X‖^2 := by
  have q : Q ≠ 0 := by intro e; simp [e] at pos
  have x : X ≠ 0 := by intro e; simp [e] at good
  have hq := pow_pos (norm_pos_iff.mpr q) 2
  let t := ⟪L,Q⟫ / ‖Q‖^2
  have ht : 0 < t := div_pos pos hq
  have C : ⟪L,X⟫ ≤ ‖L-t • Q‖*‖X‖ := by
    apply le_trans _ (real_inner_le_norm (L-t • Q) X)
    rw [inner_sub_left,real_inner_smul_left]
    linarith only [mul_nonpos_of_nonneg_of_nonpos ht.le bad]
  have h : ‖L-t • Q‖^2 < ‖L‖^2-g := by
    rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
        abs_of_pos ht,mul_pow]
    have e : t * ‖Q‖^2 = ⟪L,Q⟫ := div_mul_cancel₀ _ hq.ne'
    have u : g < t*⟪L,Q⟫ := by
      unfold t
      rw [div_mul_eq_mul_div,lt_div_iff₀ hq,←sq]
      exact gap
    linarith only [u,congrArg (fun a => t*a) e]
  have z := pow_le_pow_left₀ good.le C 2
  rw [mul_pow] at z
  exact z.trans_lt (mul_lt_mul_of_pos_right h (pow_pos (norm_pos_iff.mpr x) 2))

theorem mandatory {L Q X : E} (pos : 0 < ⟪L,Q⟫)
    (gap : 0.47*‖Q‖^2 < ⟪L,Q⟫^2) (unit : ‖X‖^2 ≤ 1.01)
    (cost : ‖L‖^2 ≤ 1.0174) (meter : 0.7437 ≤ ⟪L,X⟫) :
    0 < ⟪Q,X⟫ := by
  by_contra! bad
  have h := support pos gap bad (by linarith)
  have u := mul_le_mul_of_nonneg_right cost (sq_nonneg ‖X‖)
  linarith only [pow_le_pow_left₀ (by norm_num) meter 2, h, u, unit]

#print axioms support
#print axioms mandatory
end RingLab.Outside
