import Support

/-! The budget is the pressure in reference units. The turn is the
component along b. All vectors are real. -/
noncomputable section
namespace RingLab.Remote
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The cap only permits a given amount of transverse displacement. -/
theorem active {b Y Q : E} {z p : ℝ} (unit : ‖b‖^2 = 1)
    (hz : 0 < z) (hp : 0 < p) (cap : ‖Y‖^2 ≤ p)
    (turn : z ≤ ⟪b,Y⟫) (sign : 0 < ⟪b,Q⟫)
    (gap : (p-z^2)*‖Q‖^2 < p*⟪b,Q⟫^2) : 0 < ⟪Q,Y⟫ := by
  by_contra! bad
  have cost : (p-z^2)/p*‖Q‖^2 < ⟪b,Q⟫^2 := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ hp]
    linarith only [gap]
  have h := Outside.support sign cost bad (hz.trans_le turn)
  rw [unit,show 1-(p-z^2)/p=z^2/p by field_simp; ring] at h
  have h1 := mul_le_mul_of_nonneg_left cap (div_nonneg (sq_nonneg z) hp.le)
  rw [div_mul_cancel₀ _ hp.ne'] at h1
  exact (pow_le_pow_left₀ hz.le turn 2).not_gt (h.trans_le h1)

/-- Point both ways. A comparison against both signs rules out an
absolute-speed maximum even if the competing ring is reversed. -/
theorem both {b Y L K : E} {z p : ℝ} (unit : ‖b‖^2 = 1)
    (hz : 0 < z) (hp : 0 < p) (cap : ‖Y‖^2 ≤ p)
    (turn : z ≤ ⟪b,Y⟫)
    (sp : 0 < ⟪b,L-K⟫) (sm : 0 < ⟪b,L+K⟫)
    (gp : (p-z^2)*‖L-K‖^2 < p*⟪b,L-K⟫^2)
    (gm : (p-z^2)*‖L+K‖^2 < p*⟪b,L+K⟫^2) :
    |⟪K,Y⟫| < ⟪L,Y⟫ := by
  have p1 := active unit hz hp cap turn sp gp
  have p2 := active unit hz hp cap turn sm gm
  rw [inner_sub_left] at p1
  rw [inner_add_left] at p2
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

def transverse (b Q : E) : E := Q - ⟪b,Q⟫ • b

theorem orthogonal {b Q : E} (unit : ‖b‖^2 = 1) : ⟪b,transverse b Q⟫ = 0 := by
  rw [transverse,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,unit]
  ring

theorem mass {b Q : E} (unit : ‖b‖^2 = 1) :
    ‖transverse b Q‖^2 = ‖Q‖^2 - ⟪b,Q⟫^2 ∧
    ⟪Q,transverse b Q⟫ = ‖transverse b Q‖^2 := by
  have h : ‖transverse b Q‖^2 = ‖Q‖^2 - ⟪b,Q⟫^2 := by
    rw [transverse,norm_sub_sq_real,real_inner_smul_right,norm_smul,
      Real.norm_eq_abs,mul_pow,sq_abs,unit,real_inner_comm Q b]
    ring
  refine ⟨h,?_⟩
  rw [h,transverse,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      real_inner_comm Q b]
  ring

/-- Tilt into the direction of the challenger while keeping the turn paid. -/
theorem tilt {b Q : E} {ε θ β z p : ℝ} (unit : ‖b‖^2 = 1)
    (scale : z < θ) (useDose : β*‖transverse b Q‖^2 = 1+ε)
    (slack : θ^2*(1+β^2*‖transverse b Q‖^2) < p) :
    let Y := θ • (b+β • transverse b Q)
    z < ⟪b,Y⟫ ∧ ‖Y‖^2 < p ∧ ⟪Q,Y⟫ = θ*(⟪b,Q⟫+1+ε) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [real_inner_smul_right,inner_add_right,real_inner_smul_right,
        orthogonal unit,real_inner_self_eq_norm_sq,unit]
    simpa using scale
  · rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,norm_add_sq_real,unit,
        real_inner_smul_right,orthogonal unit,norm_smul,
        Real.norm_eq_abs,mul_pow,sq_abs]
    simpa using slack
  · rw [real_inner_smul_right,inner_add_right,real_inner_smul_right,(mass unit).2,
        useDose,real_inner_comm Q b]
    ring

#print axioms active
#print axioms both
#print axioms orthogonal
#print axioms mass
#print axioms tilt
end RingLab.Remote
