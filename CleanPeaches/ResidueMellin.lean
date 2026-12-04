/-
Adapted from the PAL-RH construction by Christopher D. Pang and Hearthline, Apache-2.0.
Source: Grativy6/rh_proof_redteam, 99c40f154e81e6ef4f6c348f2ab3b5302559bd5a,
pal-rh/PALRH.lean. This module extracts the Mellin calculation and its local norm bound.
-/
module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic

/-!
# The Mellin measurement of a residue row

On the cell of address k, the d-th reading is (k mod d) / d. Its Mellin transform
contains a factor of the actual Riemann zeta function. A zero in the open right
half of the critical strip therefore annihilates every reading. The constant one
has measurement 1/s there. The last lemma measures the cost of confining this
discrepancy to a short interval.
-/

@[expose] public section

noncomputable section
open Complex Filter Set MeasureTheory Asymptotics
open scoped Topology
namespace CleanPeaches

/-- Reciprocal cells (1/(k+1), 1/k] carry the residue of k modulo d. -/
def sensor (d : ℕ) (x : ℝ) : ℂ :=
  ((⌊x⁻¹⌋₊ % d : ℕ) : ℂ) / d

/-- The unbalanced floor, used only where its Mellin integral converges. -/
def stair (x : ℝ) : ℂ := (⌊x⁻¹⌋₊ : ℕ)

theorem sensor_norm_le {d : ℕ} (hd : 0 < d) (x : ℝ) : ‖sensor d x‖ ≤ 1 := by
  have hm := Nat.mod_lt ⌊x⁻¹⌋₊ hd
  rw [sensor, norm_div, Complex.norm_natCast, Complex.norm_natCast, div_le_one (by positivity)]
  exact_mod_cast hm.le

theorem sensor_measurable (d : ℕ) : Measurable (sensor d) := by
  exact (measurable_of_countable (fun k : ℕ ↦ ((k % d : ℕ) : ℂ) / d)).comp
    (Nat.measurable_floor.comp measurable_inv)

theorem sensor_of_one_lt {x : ℝ} (hx : 1 < x) (d : ℕ) : sensor d x = 0 := by
  have hfloor : ⌊x⁻¹⌋₊ = 0 := Nat.floor_eq_zero.mpr (inv_lt_one_of_one_lt₀ hx)
  simp [sensor, hfloor]

theorem sensor_eq {d : ℕ} (hd : 0 < d) (x : ℝ) :
    sensor d x = (d : ℂ)⁻¹ * stair x - stair ((d : ℝ) * x) := by
  have hfloor : ⌊((d : ℝ) * x)⁻¹⌋₊ = ⌊x⁻¹⌋₊ / d := by
    rw [mul_inv_rev, ← div_eq_mul_inv, Nat.floor_div_natCast]
  have hn : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have h := Nat.mod_add_div ⌊x⁻¹⌋₊ d
  have hc : ((⌊x⁻¹⌋₊ % d : ℕ) : ℂ) + (d : ℂ) * ((⌊x⁻¹⌋₊ / d : ℕ) : ℂ) = ⌊x⁻¹⌋₊ := by
    exact_mod_cast h
  simp only [sensor, stair, hfloor]
  field_simp
  simp only [one_div]
  linear_combination hc

private lemma eventually_zero_bound {f : ℝ → ℂ} (hf : ∀ x > 1, f x = 0) (a : ℝ) :
    f =O[atTop] fun x => x ^ (-a) := by
  apply Asymptotics.IsBigO.of_bound 1
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  simp [hf x hx]

private lemma stair_norm (x : ℝ) : ‖stair x‖ ≤ ‖x⁻¹‖ := by
  rw [stair, Complex.norm_natCast, Real.norm_eq_abs]
  by_cases hx : 0 ≤ x⁻¹
  · exact (Nat.floor_le hx).trans (le_abs_self _)
  · simp [Nat.floor_eq_zero.mpr (lt_trans (lt_of_not_ge hx) zero_lt_one)]

private lemma stair_convergent {s : ℂ} (hs : 1 < s.re) : MellinConvergent stair s := by
  apply mellinConvergent_of_isBigO_rpow (a := s.re + 1) (b := 1)
  · have hi : ContinuousOn (fun x : ℝ => x⁻¹) (Ioi 0) :=
      continuousOn_id.inv₀ fun x hx => ne_of_gt hx
    apply (hi.locallyIntegrableOn measurableSet_Ioi).mono
    · have hm : Measurable stair := (measurable_of_countable (fun k : ℕ ↦ (k : ℂ))).comp
        (Nat.measurable_floor.comp measurable_inv)
      exact hm.aestronglyMeasurable
    · exact .of_forall stair_norm
  · apply eventually_zero_bound
    intro x hx
    simp [stair, Nat.floor_eq_zero.mpr (inv_lt_one_of_one_lt₀ hx)]
  · linarith
  · apply isBigO_of_le _
    intro x
    simpa only [Real.rpow_neg_one] using stair_norm x
  · exact hs

private lemma sensor_differentiable {d : ℕ} (hd : 0 < d) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (mellin (sensor d)) s := by
  apply mellin_differentiableAt_of_isBigO_rpow (a := s.re + 1) (b := 0)
  · apply (locallyIntegrableOn_const (1 : ℝ)).mono (sensor_measurable d).aestronglyMeasurable
    exact .of_forall fun x => by simpa using sensor_norm_le hd x
  · exact eventually_zero_bound (fun x hx => sensor_of_one_lt hx d) _
  · linarith
  · apply isBigO_of_le _
    intro x
    simpa using sensor_norm_le hd x
  · exact hs

private lemma zeta_eq_stair {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s * mellin stair s := by
  have hsum (n : ℕ) : (∑ k ∈ Finset.Icc 1 n, (1 : ℕ → ℂ) k) = n := by
    simp [Nat.card_Icc]
  have hb : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (1 : ℕ → ℂ) k)
      =O[atTop] fun n => (n : ℝ) ^ (1 : ℝ) := by
    apply isBigO_of_le _
    intro n
    simp
  rw [← LSeries_one_eq_riemannZeta (s := s) hs,
    LSeries_eq_mul_integral _ zero_le_one hs (LSeriesSummable_one_iff.mpr hs) hb]
  congr 1
  simp only [hsum]
  let f : ℝ → ℂ := fun x => (⌊x⌋₊ : ℕ)
  change _ = mellin (fun x => f x⁻¹) s
  rw [mellin_comp_inv, mellin]
  let g : ℝ → ℂ := fun x => (x : ℂ) ^ (-s - 1) • f x
  change _ = ∫ x in Ioi 0, g x
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (Ici_subset_Ioi.mpr (zero_lt_one : (0 : ℝ) < 1)) (f := g) (by
        intro x hx
        have hlt : x < 1 := lt_of_not_ge hx.2
        simp [g, f, Nat.floor_eq_zero.mpr hlt]), integral_Ici_eq_integral_Ioi]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x _
  simp only [g, f, smul_eq_mul, neg_add_rev, sub_eq_add_neg]
  ring_nf

private lemma mellin_subtract {f g : ℝ → ℂ} {s : ℂ}
    (hf : MellinConvergent f s) (hg : MellinConvergent g s) :
    mellin (fun x => f x - g x) s = mellin f s - mellin g s := by
  simp only [mellin, smul_sub]
  exact integral_sub hf hg

private lemma mellin_sensor_right {d : ℕ} (hd : 0 < d) {s : ℂ} (hs : 1 < s.re) :
    s * mellin (sensor d) s = ((d : ℂ)⁻¹ - (d : ℂ) ^ (-s)) * riemannZeta s := by
  have h : sensor d = fun x => (d : ℂ)⁻¹ • stair x - stair ((d : ℝ)*x) :=
    funext (sensor_eq hd)
  have hc := stair_convergent hs
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [h, mellin_subtract (hc.const_smul _) ((MellinConvergent.comp_mul_left hd').mpr hc),
    mellin_const_smul, mellin_comp_mul_left _ _ hd', zeta_eq_stair hs]
  push_cast
  simp only [smul_eq_mul]
  ring

/-- Exact Mellin response of one balanced reading throughout the half-plane of convergence. -/
theorem mellin_sensor_identity {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1)
    {d : ℕ} (hd : 0 < d) :
    s * mellin (sensor d) s = ((d:ℂ)⁻¹-(d:ℂ)^(-s))*riemannZeta s := by
  let U : Set ℂ := {z | 0 < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  let F := fun z : ℂ => (z-1) * (z * mellin (sensor d) z)
  let G := fun z : ℂ => ((d : ℂ)⁻¹ - (d : ℂ)^(-z)) * riemannZeta₁ z
  have hD : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hF : AnalyticOnNhd ℂ F U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro z hz
    exact (((differentiableAt_id.sub_const 1).mul
      (differentiableAt_id.mul (sensor_differentiable hd hz))).differentiableWithinAt)
  have hG : AnalyticOnNhd ℂ G U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro z _
    exact ((differentiableAt_const _).sub
      (differentiableAt_id.neg.const_cpow (Or.inl hD)) |>.mul
      (differentiable_riemannZeta₁ z)).differentiableWithinAt
  have hfactor (z : ℂ) (hz1 : z ≠ 1) : (z-1) * riemannZeta z = riemannZeta₁ z := by
    rw [riemannZeta_eq_inv_sub_mul hz1]
    field_simp [sub_ne_zero.mpr hz1]
  have heq : EqOn F G U :=
    hF.eqOn_of_preconnected_of_eventuallyEq hG (convex_halfSpace_re_gt 0).isPreconnected
      (by norm_num [U] : (2 : ℂ) ∈ U)
      (eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_re).mem_nhds
          (by norm_num : (1 : ℝ) < (2 : ℂ).re)) (by
        intro z (hz : 1 < z.re)
        have h1 : z ≠ 1 := by rintro rfl; norm_num at hz
        dsimp [F, G]
        rw [mellin_sensor_right hd hz, ← hfactor z h1]
        ring))
  have h := heq (show s ∈ U from hs)
  dsimp [F, G] at h
  rw [← hfactor s hs1] at h
  apply mul_left_cancel₀ (sub_ne_zero.mpr hs1)
  calc
    _ = _ := h
    _ = _ := by ring

/-- Lebesgue length assigns cell k the weight 1/(k(k+1)). -/
abbrev cellMeasure : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
abbrev CellSpace := Lp ℂ 2 cellMeasure

private instance : IsFiniteMeasure cellMeasure :=
  isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioc])

/-- The constant function one on the reciprocal cells. -/
def cellConstant : CellSpace := (memLp_const (μ := cellMeasure) (1 : ℂ)).toLp _

/-- The conjugate Mellin weight representing the measurement in the complex Hilbert space. -/
def kernelFn (s : ℂ) (x : ℝ) : ℂ := starRingEnd ℂ ((x : ℂ) ^ (s-1))

/-- The Mellin weight is square-integrable on the unit interval to the right of the critical line. -/
theorem kernel_mem {s : ℂ} (hs : 1/2 < s.re) :
    MemLp (kernelFn s) 2 cellMeasure := by
  have hm : Measurable (kernelFn s) := by unfold kernelFn; fun_prop
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2
  change IntegrableOn _ (Ioc (0 : ℝ) 1)
  have hi : IntegrableOn (fun x : ℝ => x ^ (2*(s.re-1))) (Ioc (0 : ℝ) 1) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo (by finiteness)).mpr
      ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith))
  apply hi.congr_fun _ measurableSet_Ioc
  intro x hx
  change x ^ (2*(s.re-1)) = ‖starRingEnd ℂ ((x : ℂ)^(s-1))‖ ^ 2
  rw [Complex.norm_conj, norm_cpow_eq_rpow_re_of_pos hx.1, sub_re, one_re,
    mul_comm (2:ℝ), Real.rpow_mul hx.1.le, Real.rpow_two]

private theorem kernel_inner {s : ℂ} (hs : 1/2 < s.re) {f : ℝ → ℂ}
    (hf : MemLp f 2 cellMeasure) :
    inner ℂ ((kernel_mem hs).toLp _) (hf.toLp _) =
      ∫ x in Ioc (0 : ℝ) 1, (x : ℂ)^(s-1) * f x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(kernel_mem hs).coeFn_toLp, hf.coeFn_toLp] with x hx hfx
  rw [RCLike.inner_apply', hx, hfx]
  simp [kernelFn]

private theorem kernel_target {s : ℂ} (hs : 1/2 < s.re) :
    inner ℂ ((kernel_mem hs).toLp _) cellConstant = 1/s := by
  rw [cellConstant, kernel_inner hs]
  simp only [mul_one]
  rw [← intervalIntegral.integral_of_le zero_le_one, integral_cpow (Or.inl (by
    rw [sub_re, one_re]; linarith)), sub_add_cancel]
  have hs0 : s ≠ 0 := ne_zero_of_re_pos (by linarith)
  simp [Complex.zero_cpow hs0]

def cellMoment {s : ℂ} (hs : 1/2<s.re) : CellSpace →L[ℂ] ℂ :=
  innerSL ℂ ((kernel_mem hs).toLp _)

def cellSensor (d : ℕ) (hd : 0<d) : CellSpace :=
  (MemLp.of_bound (μ:=cellMeasure) (p:=2) (sensor_measurable d).aestronglyMeasurable 1
    (.of_forall (sensor_norm_le hd))).toLp _

theorem moment_constant {s : ℂ} (hs : 1/2<s.re) : cellMoment hs cellConstant=1/s :=
  kernel_target hs

theorem moment_sensor {s : ℂ} (hs : 1/2<s.re) (hs1 : s≠1) {d : ℕ} (hd : 0<d) :
    s * cellMoment hs (cellSensor d hd) = ((d:ℂ)⁻¹-(d:ℂ)^(-s))*riemannZeta s := by
  have eq : cellMoment hs (cellSensor d hd) = mellin (sensor d) s := by
    change inner ℂ ((kernel_mem hs).toLp _) (cellSensor d hd) = _
    rw [cellSensor,kernel_inner hs,mellin]
    symm
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    intro x hx
    have h : 1<x := lt_of_not_ge fun hle => hx.2 ⟨hx.1,hle⟩
    simp [sensor_of_one_lt h]
  rw [eq]
  exact mellin_sensor_identity (by linarith) hs1 hd

theorem norm_sq_cells (v : CellSpace) :
    ‖v‖ ^ 2 = ∫ x, ‖v x‖ ^ 2 ∂cellMeasure := by
  apply Complex.ofReal_injective
  calc
    ((‖v‖ ^ 2 : ℝ) : ℂ) = inner ℂ v v := by simp only [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
    _ = ∫ x, ((‖v x‖ ^ 2 : ℝ) : ℂ) ∂cellMeasure := by
      rw [L2.inner_def]
      simp only [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow, RCLike.ofReal_eq_complex_ofReal]
    _ = _ := integral_ofReal


/-- If the discrepancy is confined to (0,u], only the norm of the wave on
that interval is available to pay for its fixed Mellin observation. -/
theorem localized_moment {s : ℂ} (hs : 1/2 < s.re) {u : ℝ} (hu : 0<u) (h1 : u≤1)
    (v : CellSpace) (vanish : ∀ᵐ x ∂cellMeasure, u<x → v x=0) :
    (2*s.re-1)*‖cellMoment hs v‖^2 ≤ u^(2*s.re-1)*‖v‖^2 := by
  let A := Ioc (0:ℝ) u
  let K := kernelFn s
  have hA : MeasurableSet A := measurableSet_Ioc
  have full := kernel_mem hs
  have part : MemLp (A.indicator K) 2 cellMeasure := full.indicator hA.nullMeasurableSet
  let cut := part.toLp _
  have belongs : ∀ᵐ x ∂cellMeasure, x ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have equal : cellMoment hs v=inner ℂ cut v := by
    change inner ℂ (full.toLp _) v = _
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [full.coeFn_toLp,part.coeFn_toLp,belongs,vanish] with x hF hP hx hz
    change cut x=A.indicator K x at hP
    rw [hF,hP]
    by_cases keep : x∈A
    · rw [Set.indicator_of_mem keep]
    · have far : u<x := lt_of_not_ge fun le => keep ⟨hx.1,le⟩
      simp [hz far]
  have cap : ‖cut‖^2=u^(2*s.re-1)/(2*s.re-1) := by
    rw [norm_sq_cells]
    calc
      _ = ∫ x in Ioc (0:ℝ) 1, A.indicator (fun x : ℝ => x^(2*(s.re-1))) x := by
        apply integral_congr_ae
        filter_upwards [part.coeFn_toLp,belongs] with x hp hx
        change cut x=A.indicator K x at hp
        rw [hp]
        by_cases keep : x∈A
        · rw [Set.indicator_of_mem keep,Set.indicator_of_mem keep]
          change ‖starRingEnd ℂ ((x:ℂ)^(s-1))‖^2=_
          rw [Complex.norm_conj,norm_cpow_eq_rpow_re_of_pos hx.1,sub_re,one_re,
            mul_comm (2:ℝ),Real.rpow_mul hx.1.le,Real.rpow_two]
        · simp [Set.indicator_of_notMem keep]
      _ = ∫ x in Ioc (0:ℝ) u, x^(2*(s.re-1)) := by
        rw [MeasureTheory.setIntegral_indicator hA]
        rw [inter_eq_right.mpr (Ioc_subset_Ioc le_rfl h1)]
      _ = _ := by
        rw [←intervalIntegral.integral_of_le hu.le,integral_rpow (Or.inl (by linarith)),
          show 2*(s.re-1)+1=2*s.re-1 by ring,Real.zero_rpow (by linarith : 2*s.re-1≠0),sub_zero]
  rw [equal]
  have hi := pow_le_pow_left₀ (norm_nonneg (inner ℂ cut v)) (norm_inner_le_norm cut v) 2
  rw [mul_pow,cap] at hi
  have hp : 0<2*s.re-1 := by linarith
  calc
    _ ≤ (2*s.re-1)*(u^(2*s.re-1)/(2*s.re-1)*‖v‖^2) := mul_le_mul_of_nonneg_left hi hp.le
    _ = _ := by field_simp

end CleanPeaches
