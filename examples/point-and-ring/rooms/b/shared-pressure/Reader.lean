import Joining
import PressureAllowance

/-! The joint reading identifies the reference on all reachable profiles.
A separate one-sided error allowance suffices for the location question. -/
noncomputable section
namespace RingLab.SharedPressure
open Real Set MeasureTheory RingLab.Mixture RingLab.Gauge RingLab.Withdraw
open RingLab.Fork RingLab.Band RingLab.FiniteWidth CleanPeaches.CorpusReceipt
variable {F : World}

theorem vanishes (recov : recovered F) (s : ℝ) (hs : 0 ≤ s) : error F s = 0 := by
  unfold error Fork.residual well innerP
  have h : (∫ q in Ioi (0:ℝ), (classic+(-1:ℝ) • F.val) s q *
      (classic+(-1:ℝ) • F.val) s q) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro q hq
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,recov s q hs hq]
    ring
  rw [h,zero_div]

theorem zero_iff (F : World) : eight F = 0 ↔ recovered F := by
  constructor
  · exact fun h => eight_restore h.le
  · intro recov
    have z (s : ℝ) (hs : 0 ≤ s) : mismatch F s = 0 := by
      rw [←Fork.identity F hs,vanishes recov 0 (by norm_num),
          vanishes recov 1 (by norm_num),vanishes recov s hs]
      ring
    rw [←eight_eq,score,z _ (by norm_num),z _ (by norm_num)]
    ring

theorem reference_decoder : Decodes eight recovered (fun _ => ()) := by
  apply (decodes_iff ..).mpr
  intro x y h _
  exact propext (by rw [← zero_iff,← zero_iff,h])

def pass (F : World) :=
  dp F 0 ≤ 0 ∧ dp F 1 ≤ 0 ∧ 0 ≤ dp F (5/4) ∧ dp F 2 ≤ 0 ∧
  0 ≤ di F 0 (5/4) ∧ di F 3 (7/2) ≤ 0 ∧ di F 0 2 ≤ 0 ∧ 0 ≤ di F 3 5

theorem mark_eq (recov : recovered F) {s : ℝ} (hs : 0 ≤ s) :
    dp F s = 0 := by
  have h : well F.val s = well classic s := by
    unfold well innerP
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
    simp only [recov s q hs hq]
  exact sub_eq_zero.mpr h

theorem turn_eq (recov : recovered F) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    di F s t = 0 := by
  have z (r : ℝ) (hr : 0 ≤ r) : F.val r 0 = classic r 0 := by
    obtain ⟨ι,fi,c,a,_,e⟩ := F.property
    have hc : Continuous (F.val r) := by
      rw [e]
      exact continuous_iff_continuousAt.mpr fun q =>
        (radial_first c a _ _ q).continuousAt
    have hc' : Continuous (classic r) := by unfold classic ω;fun_prop
    have eq : EqOn (F.val r) (classic r) (Ioi (0:ℝ)) :=
      fun q hq => recov r q hr hq
    exact eq.closure hc hc' (by simp)
  apply sub_eq_zero.mpr
  unfold record turn
  apply intervalIntegral.integral_congr
  intro r hr
  apply z
  have h : min s t ≤ r := hr.1
  exact (le_min hs ht).trans h

theorem pass_iff (F : World) : pass F ↔ recovered F := by
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h⟩
    apply eight_restore
    unfold eight
    linarith
  · intro cert
    unfold pass
    rw [mark_eq cert (by norm_num : (0:ℝ)≤0),
        mark_eq cert (by norm_num : (0:ℝ)≤1),
        mark_eq cert (by norm_num : (0:ℝ)≤5/4),
        mark_eq cert (by norm_num : (0:ℝ)≤2),
        turn_eq cert (by norm_num : (0:ℝ)≤0) (by norm_num : (0:ℝ)≤5/4),
        turn_eq cert (by norm_num : (0:ℝ)≤3) (by norm_num : (0:ℝ)≤7/2),
        turn_eq cert (by norm_num : (0:ℝ)≤0) (by norm_num : (0:ℝ)≤2),
        turn_eq cert (by norm_num : (0:ℝ)≤3) (by norm_num : (0:ℝ)≤5)]
    norm_num

theorem one_bit : Decodes pass recovered (fun _ => ()) := by
  apply (decodes_iff ..).mpr
  intro x y h _
  exact propext (by rw [←pass_iff,←pass_iff,h])

theorem positive {F : World} (other : ¬recovered F) : 0 < eight F := by
  by_contra! h
  exact other (eight_restore h)

/-- Pressure measured against zero at infinity, signed turn in radians.
The tolerances use the indicated directions and the actual reference values. -/
structure Readings (F : World) (r : ℝ) : Prop where
  p0 : dp F 0 ≤ r/32
  p1 : dp F 1 ≤ r/256
  pa : -dp F (5/4) ≤ r*(2/729)
  pb : dp F 2 ≤ r/864
  firstA : -di F 0 (5/4) ≤ r*(5/36)
  lastA : di F 3 (7/2) ≤ r/144
  firstB : di F 0 2 ≤ r/6
  lastB : -di F 3 5 ≤ r/48

theorem reference_values :
    reading 0 original = 1/32 ∧ reading 1 original = 1/256 ∧
    reading (5/4) original = 2/729 ∧ reading 2 original = 1/864 ∧
    record 0 (5/4) original = 5/36 ∧ record 3 (7/2) original = 1/144 ∧
    record 0 2 original = 1/6 ∧ record 3 5 original = 1/48 := by
  rw [(standard (by norm_num : (0:ℝ)≤0)).1,(standard (by norm_num : (0:ℝ)≤1)).1,
      (standard (by norm_num : (0:ℝ)≤5/4)).1,(standard (by norm_num : (0:ℝ)≤2)).1]
  unfold record original classic turn
  rw [one_turn (by norm_num) (by norm_num) (by norm_num),
      one_turn (by norm_num) (by norm_num) (by norm_num),
      one_turn (by norm_num) (by norm_num) (by norm_num),
      one_turn (by norm_num) (by norm_num) (by norm_num)]
  norm_num [widthAt]

theorem allowance {r : ℝ} (h : Readings F r) : eight F ≤ 6457/576*r := by
  unfold eight
  linarith only [h.p0,h.p1,h.pa,h.pb,h.firstA,h.lastA,h.firstB,h.lastB]

theorem end_error {r : ℝ} (h : Readings F r) : error F 3 ≤ 6457/1620*r := by
  have mono : error F 3 ≤ error F (5/4) :=
    Fork.decreasing (Fork.valid F) (by norm_num) (by norm_num)
  linarith only [mono,eight_lower F,allowance h]

theorem forty_two (h : Readings F (1/100000000)) (cap : AtMost 42 F.val) :
    Located F := by
  apply WidthReader.band_of_error
  intro q hq
  have err : (amp F.val q - amp classic q)^2 ≤ 86*error F 3 := by
    have eq : (amp F.val q - amp classic q)^2 =
        Mixture.speed ((Fork.residual F) 3) q := by
      rw [← squared _ hq]
      simp only [amp,Fork.residual,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [eq,error,Fork.residual]
    obtain ⟨ι,fi,c,a,card,ha,e⟩ := residual_count cap
    rw [e]
    have n : (Fintype.card ι:ℝ) ≤ 43 := by exact_mod_cast card
    apply (profile c a ha (by norm_num : (0:ℝ)≤3) hq).trans
    exact mul_le_mul_of_nonneg_right (by linarith) (well_nonneg _ _)
  have pos := crest_pos
  rw [←sq_lt_sq₀ (abs_nonneg _) (by positivity),sq_abs,mul_pow,crest_value]
  apply lt_of_le_of_lt (err.trans (mul_le_mul_of_nonneg_left (end_error h)
    (by norm_num)))
  field_simp
  linarith [exp_one_lt_d9]

#print axioms vanishes
#print axioms zero_iff
#print axioms reference_decoder
#print axioms mark_eq
#print axioms turn_eq
#print axioms pass_iff
#print axioms one_bit
#print axioms positive
#print axioms reference_values
#print axioms allowance
#print axioms end_error
#print axioms forty_two
end RingLab.SharedPressure
