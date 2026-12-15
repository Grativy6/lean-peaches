import TwoArms
import PressureAllowance

/-! The exact timing threshold gives a quantitative estimate to its left.
At one ppm, every t in [1,9/8] and five widths are affordable. -/
noncomputable section
namespace RingLab.Fork
open Real Set RingLab.Mixture RingLab.Gauge RingLab.FiniteWidth RingLab.Band
variable {t : ℝ} {F : World}

theorem early_ref (l : 1 ≤ t) (u : t ≤ 9/8) :
    record 0 t original ≤ 9/68 := by
  unfold record original classic turn
  have ht : 0 < t := by linarith
  rw [one_turn (by norm_num) (by norm_num) (by linarith),div_le_iff₀ (by positivity)]
  linarith

theorem late_ref (l : 1 ≤ t) (u : t ≤ 9/8) :
    record 3 (Axis.matchTime t) original ≤ 1/272 := by
  unfold record original classic turn Axis.matchTime
  have ht : 0 < t := by linarith
  rw [one_turn (by norm_num) (by norm_num) (by positivity), div_le_iff₀ (by positivity)]
  linarith

theorem weighted_ref (l : 1 ≤ t) :
    weight t * reading t original ≤ 1/32 := by
  have pos : 0 < widthAt t := by unfold widthAt; linarith
  rw [(standard (by linarith : 0≤t)).1,weight]
  field_simp
  unfold widthAt
  linarith

/-- Relative errors refer to the actual supported time t. Only the
directions needed by the comparison are used. -/
structure Reports (F : World) (t : ℝ) : Prop where
  p0 : dp F 0 ≤ reading 0 original / 1000000
  p1 : dp F 1 ≤ reading 1 original / 1000000
  pt : -dp F t ≤ reading t original / 1000000
  early : -di F 0 t ≤ record 0 t original / 1000000
  late : di F 3 (Axis.matchTime t) ≤ record 3 (Axis.matchTime t) original / 1000000

theorem final_norm (l : 1 ≤ t) (u : t ≤ 9/8) (reports : Reports F t) :
    error F 3 ≤ 0.00000028 := by
  have top : weight t ≤ 289/32 := by
    rw [weight_eq]
    have h : (1+t)^2 ≤ (1+9/8)^2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith only [h]
  have low := uncertainty (F:=F) l (by linarith) (by linarith)
  have a := (standard (by norm_num : (0:ℝ)≤0)).1
  have b := (standard (by norm_num : (0:ℝ)≤1)).1
  norm_num [widthAt] at a b
  have w := mul_le_mul_of_nonneg_left reports.pt
    (show 0 ≤ weight t by unfold weight;positivity)
  have f := mul_le_mul_of_nonneg_right top
    (show 0 ≤ error F 3 from well_nonneg _ _)
  unfold mismatch at low
  linarith only [low,f,reports.p0,reports.p1,w,reports.early,reports.late,
    a,b,weighted_ref l,early_ref l u,late_ref l u]

theorem robust (l : 1 ≤ t) (u : t ≤ 9/8)
    (reports : Reports F t) (cap : AtMost 5 F.val) : Located F := by
  apply WidthReader.band_of_error
  intro q hq
  have err : (amp F.val q - amp classic q)^2 ≤ 12*error F 3 := by
    have eq : (amp F.val q - amp classic q)^2 =
        Mixture.speed ((residual F) 3) q := by
      rw [← squared _ hq]
      simp only [amp,residual,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [eq,error,residual]
    obtain ⟨ι,fi,c,a,card,ha,e⟩ := residual_count cap
    rw [e]
    have n : (Fintype.card ι:ℝ) ≤ 6 := by exact_mod_cast card
    apply (profile c a ha (by norm_num : (0:ℝ)≤3) hq).trans
    exact mul_le_mul_of_nonneg_right (by linarith) (well_nonneg _ _)
  have pos := crest_pos
  rw [←sq_lt_sq₀ (abs_nonneg _) (by positivity),sq_abs,mul_pow,crest_value]
  apply lt_of_le_of_lt (err.trans (mul_le_mul_of_nonneg_left (final_norm l u reports)
    (by norm_num)))
  field_simp
  linarith [exp_one_lt_d9]

/-- For a continuous path along which the other four readings are
correct, opposite signs of this quadratic balance give the fifth one. -/
theorem fifth_on_path (flow : ℝ → World) (t : ℝ)
    (tpos : 0 ≤ t)
    (earlier : ∀ u ∈ Icc (0:ℝ) 1, dp (flow u) 0 = 0 ∧ dp (flow u) 1 = 0 ∧
      di (flow u) 0 t = 0 ∧ di (flow u) 3 (Axis.matchTime t) = 0)
    (cont : ContinuousOn (fun u =>
      2*error (flow u) 0 + 8*error (flow u) 1 - weight t*error (flow u) t) (Icc 0 1))
    (left : 2*error (flow 0) 0 + 8*error (flow 0) 1 < weight t*error (flow 0) t)
    (right : weight t*error (flow 1) t < 2*error (flow 1) 0 + 8*error (flow 1) 1) :
    ∃ u ∈ Icc (0:ℝ) 1, dp (flow u) t = 0 := by
  obtain ⟨u,hu,eq⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) cont
    (show (0:ℝ) ∈ Icc _ _ from ⟨sub_nonpos.mpr left.le,sub_nonneg.mpr right.le⟩)
  refine ⟨u,hu,?_⟩
  obtain ⟨h0,h1,e,s⟩ := earlier u hu
  change 2*error (flow u) 0 + 8*error (flow u) 1 - weight t*error (flow u) t = 0 at eq
  rw [identity (flow u) tpos,mismatch,h0,h1,e,s] at eq
  have p : 0 < weight t := by rw [weight_eq]; positivity
  exact (mul_eq_zero.mp (show weight t*dp (flow u) t = 0 by linarith only [eq])).resolve_left p.ne'

#print axioms early_ref
#print axioms late_ref
#print axioms weighted_ref
#print axioms final_norm
#print axioms robust
#print axioms fifth_on_path
end RingLab.Fork
