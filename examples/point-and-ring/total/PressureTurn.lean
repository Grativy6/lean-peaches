import Accumulation
import Mathlib.Analysis.Real.Pi.Bounds

/-! The center pressure deficit at s and the turn over [s,1+2s].
Only the reference report is under test. A signed sine recovers
the velocity, and a cosine alone recovers the peak. -/
noncomputable section
namespace RingLab.Gauge
open Real RingLab.Mixture CleanPeaches.Layer

variable {s : ℝ}

theorem standard (hs : 0 ≤ s) :
    reading s original = 1/(4*(widthAt s)^3) ∧
    record s (Axis.matchTime s) original = 1/(4*widthAt s) := by
  have p : 0 < widthAt s := by unfold widthAt; positivity
  have a : well classic s = 1/(4*(widthAt s)^3) := by
    rw [well,innerP,show classic s = ω 1 (widthAt s) by
      unfold classic widthAt width;congr 1;ring,(atom p p _ _).2]
    field_simp;ring
  refine ⟨a,?_⟩
  change turn classic s (Axis.matchTime s) = _
  rw [well,cross_turn hs realized_classic] at a
  field_simp at a ⊢
  linarith

theorem receipt (hs : 0 ≤ s) (F : World) (k : ℝ) :
    well (classic+k • F.val) s = reading s original +
      2*k*(record s (Axis.matchTime s) F/(widthAt s)^2) + k^2*reading s F := by
  rw [quadratic hs realized_classic F.property,cross_turn hs F.property]
  rfl

theorem normalized (hs : 0 ≤ s) :
    reading s original = record s (Axis.matchTime s) original / (widthAt s)^2 :=
  cross_turn hs realized_classic

theorem bounded (hs : 0 ≤ s) (F : World)
    (p : reading s F ≤ reading s original) :
    |record s (Axis.matchTime s) F| ≤ record s (Axis.matchTime s) original := by
  have hp : 0 < (widthAt s)^2 := by unfold widthAt; positivity
  have m (k : ℝ) := well_nonneg (classic+k • F.val) s
  simp_rw [receipt hs] at m
  rw [abs_le]
  constructor
  · apply (div_le_div_iff_of_pos_right hp).mp
    rw [neg_div,← normalized hs]
    linarith [m 1]
  · apply (div_le_div_iff_of_pos_right hp).mp
    rw [← normalized hs]
    linarith [m (-1)]

theorem small_turn (hs : 0 ≤ s) :
    record s (Axis.matchTime s) original ≤ 1/8 := by
  rw [(standard hs).2,widthAt,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem restore (hs : 0 ≤ s) (F : World) (k : ℝ) (unit : k^2=1)
    (p : reading s F ≤ reading s original)
    (r : record s (Axis.matchTime s) F = k*record s (Axis.matchTime s) original)
    {t q : ℝ} (ht : 0≤t) (hq : 0<q) : classic t q = k*F.val t q := by
  have w : well (classic+(-k) • F.val) s = 0 := by
    rw [receipt hs,neg_sq,unit,r,mul_div_assoc,←normalized hs]
    have h := well_nonneg (classic+(-k) • F.val) s
    rw [receipt hs,neg_sq,unit,r,mul_div_assoc,←normalized hs] at h
    linarith only [p,h,congrArg (fun y => y*reading s original) unit]
  have f := plus realized_classic (times (-k) F.property)
  have h := zero_slice f ht (Axis.zero_all f hs ht (zero hs f w)) hq
  apply sub_eq_zero.mp
  simpa [sub_eq_add_neg] using h

theorem signed (hs : 0 ≤ s) (F : World)
    (p : reading s F ≤ reading s original)
    (same : sin (record s (Axis.matchTime s) F) =
      sin (record s (Axis.matchTime s) original))
    {t q : ℝ} (ht : 0≤t) (hq : 0<q) : F.val t q = classic t q := by
  have z := abs_le.mp (bounded hs F p)
  have small := small_turn hs
  have agree := strictMonoOn_sin.injOn
    (show record s (Axis.matchTime s) F ∈ Set.Icc (-(π/2)) (π/2) by
      constructor <;> linarith [pi_gt_d2])
    (show record s (Axis.matchTime s) original ∈ Set.Icc (-(π/2)) (π/2) by
      constructor <;> linarith [pi_gt_d2]) same
  simpa using (restore hs F 1 (by norm_num) p (by simpa) ht hq).symm

theorem same_peak (hs : 0 ≤ s) (F : World)
    (p : reading s F ≤ reading s original)
    (same : |record s (Axis.matchTime s) F| = record s (Axis.matchTime s) original) :
    peak F := by
  obtain ⟨k,unit,t⟩ : ∃ k : ℝ, k^2=1 ∧
      record s (Axis.matchTime s) F = k*record s (Axis.matchTime s) original := by
    rcases le_total 0 (record s (Axis.matchTime s) F) with h|h
    · rw [abs_of_nonneg h] at same
      exact ⟨1,by norm_num,by simpa⟩
    rw [abs_of_nonpos h] at same
    exact ⟨-1,by norm_num,by linarith⟩
  have e {q : ℝ} (hq : 0 < q) : Mixture.speed (F.val 3) q = Mixture.speed (classic 3) q := by
    rw [Mixture.speed,Mixture.speed,restore hs F k unit p t (by norm_num) hq,
      mul_pow,unit,one_mul]
  intro q hq
  rcases hq.eq_or_lt with rfl|pos
  · simp [Mixture.speed];positivity
  rw [e pos,e (by norm_num),at_three]
  exact reference_peak q pos.le

def angleCos (s : ℝ) (F : World) := cos (record s (Axis.matchTime s) F)

/-- An unoriented chord observation is enough on this record. -/
theorem chord (hs : 0 ≤ s) : Permits (angleCos s) (reading s) peak original := by
  intro F same p
  apply same_peak hs F p.le
  have low := bounded hs F p.le
  unfold angleCos at same
  apply strictAntiOn_cos.injOn
  · exact ⟨abs_nonneg _,by linarith [small_turn hs,pi_gt_d2]⟩
  · exact ⟨(abs_nonneg _).trans low,by linarith [small_turn hs,pi_gt_d2]⟩
  rwa [cos_abs]

#print axioms bounded
#print axioms signed
#print axioms same_peak
#print axioms chord
end RingLab.Gauge
