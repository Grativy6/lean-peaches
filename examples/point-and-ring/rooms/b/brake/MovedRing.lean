import BrakePulse

/-! The actual time-three speed maximum of the braked swirl.
The argument controls the entire unbounded radial interval. -/
noncomputable section
namespace RingLab.Brake
open Real Set RingLab.Mixture

def slope (q : ℝ) := 1-q/4 + 64/245 * exp (-q/56) * (2*q/7-1)

theorem at_three : spin 3 = fun q => ω 1 8 q - 1/5*ω 1 7 q := by
  funext q
  rw [spin,state,terminal (by norm_num),classic,core]
  norm_num [width]

theorem speed_rate (q : ℝ) :
    HasDerivAt (Mixture.speed (spin 3)) (spin 3 q * ω 1 8 q * slope q) q := by
  have n : ω 1 7 q = (64/49)*ω 1 8 q*exp (-q/56) := by
    unfold ω
    rw [mul_assoc,mul_assoc,←exp_add,
      show -q/8+ -q/56 = -q/7 by ring]
    ring
  have d := (first 1 8 q).fun_sub ((first 1 7 q).const_mul (1/5))
  rw [at_three]
  convert (hasDerivAt_id' q).fun_mul (d.fun_pow 2) using 1 <;> try rfl
  unfold slope
  norm_num
  rw [n]
  ring

private theorem slope_rate (q : ℝ) :
    HasDerivAt slope (-1/4 + 64/245 * exp (-q/56)*(2/7-(2*q/7-1)/56)) q := by
  have id := hasDerivAt_id' q
  have p := (((id.fun_neg.div_const 56).exp.const_mul (64/245)).fun_mul
    (((id.const_mul 2).div_const 7).sub_const 1))
  convert ((id.div_const 4).const_sub 1).fun_add p using 1 <;> first | rfl | ring

theorem decreasing : StrictAntiOn slope (Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici ..)
    (fun q _ => (slope_rate q).continuousAt.continuousWithinAt) ?_
  intro q hq
  have p : 0≤q := interior_subset hq
  have e := exp_le_one_iff.mpr (show -q/56≤0 by linarith)
  rw [(slope_rate _).deriv]
  linarith only [e,mul_nonneg p (exp_pos (-q/56)).le]

theorem both_signs : 0 < slope (2.047^2) ∧ slope (2.048^2) < 0 := by
  constructor
  · unfold slope
    linarith only [add_one_le_exp ((-(2.047^2))/56)]
  · have a := add_one_le_exp (2.048^2/56)
    have h := mul_le_mul_of_nonneg_right a (exp_pos (-(2.048^2)/56)).le
    rw [←exp_add,show 2.048^2/56+ -(2.048^2)/56=(0:ℝ) by ring,exp_zero] at h
    unfold slope
    linarith only [h]

theorem crest_moved : ∃ r ∈ Ioo (2.047:ℝ) 2.048,
    ∀ q ≥ (0:ℝ), q ≠ r^2 → Mixture.speed (spin 3) q < Mixture.speed (spin 3) (r^2) := by
  obtain ⟨lo,hi⟩ := both_signs
  have c : ContinuousOn slope (Icc (2.047^2) (2.048^2)) :=
    fun x _ => (slope_rate x).continuousAt.continuousWithinAt
  obtain ⟨m,⟨a,b⟩,root⟩ := intermediate_value_Icc' (by norm_num) c ⟨hi.le,lo.le⟩
  have ma : 2.047^2<m := lt_of_le_of_ne a (by rintro e;rw [←e] at root;linarith)
  have mb : m<2.048^2 := lt_of_le_of_ne b (by rintro e;rw [e] at root;linarith)
  have mp : 0<m := by linarith
  refine ⟨√m,⟨(lt_sqrt (by norm_num)).mpr ma,(sqrt_lt' (by norm_num)).mpr mb⟩,?_⟩
  rw [sq_sqrt mp.le]
  intro q hq ne
  have co : Continuous (Mixture.speed (spin 3)) :=
    continuous_iff_continuousAt.mpr fun z => (speed_rate z).continuousAt
  have p (x : ℝ) (hx : 0≤x) : 0 < spin 3 x * ω 1 8 x :=
    mul_pos (passive (by norm_num) hx).1 (by unfold ω; positivity)
  rcases lt_or_gt_of_ne ne with l|r
  · have rising : StrictMonoOn (Mixture.speed (spin 3)) (Icc q m) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc ..) co.continuousOn
      rw [interior_Icc]
      intro x hx
      have px := hq.trans hx.1.le
      have z := decreasing px mp.le hx.2
      rw [root] at z
      rw [(speed_rate x).deriv]
      exact mul_pos (p x px) z
    exact rising ⟨le_rfl,l.le⟩ ⟨l.le,le_rfl⟩ l
  · have falling : StrictAntiOn (Mixture.speed (spin 3)) (Icc m q) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc ..) co.continuousOn
      rw [interior_Icc]
      intro x hx
      have px := mp.le.trans hx.1.le
      have z := decreasing mp.le px hx.1
      rw [root] at z
      rw [(speed_rate x).deriv]
      exact mul_neg_of_pos_of_neg (p x px) z
    exact falling ⟨le_rfl,r.le⟩ ⟨r.le,le_rfl⟩ r

#print axioms speed_rate
#print axioms decreasing
#print axioms crest_moved
end RingLab.Brake
