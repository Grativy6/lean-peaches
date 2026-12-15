import Collapse
import Transport

/-! Whole-life work across a fixed circle. The time integral has an
explicit primitive. In the fixed-energy point limit its upper bound
vanishes, even though every member has a strictly positive flux. -/
noncomputable section
namespace RingLab
open Real MeasureTheory Filter Set
open scoped Topology
variable {a ν t r : ℝ}

def passage (C a ν r : ℝ) := ∫ t in Ioi (0:ℝ), power C ν (width a ν t) r
def scale (C r : ℝ) := π*C^2/(16*r^4)
def four (x : ℝ) := (6+6*x+3*x^2+x^3)*exp (-x)

theorem four_diff (x : ℝ) : HasDerivAt four (-x^3*exp (-x)) x := by
  have h := hasDerivAt_id' x
  have d := ((((h.const_mul 6).const_add 6).fun_add ((h.fun_pow 2).const_mul 3)).fun_add
    (h.fun_pow 3)).fun_mul h.fun_neg.exp
  convert d using 1 <;> first | rfl | (norm_num;ring)

theorem passage_rate (C : ℝ) (hr : 0<r) (hs : 0<width a ν t) :
    HasDerivAt (fun b => scale C r*four (z (width a ν b) r))
      (power C ν (width a ν t) r) t := by
  have h := (hasDerivAt_const t (2*r^2)).fun_div (width' a ν t) hs.ne'
  have d := ((four_diff _).comp t h).const_mul (scale C r)
  convert d using 1 <;> first | rfl | (unfold power z scale gradMass;norm_num;field_simp;ring)

theorem total_passage (C : ℝ) (ha : 0<a) (hv : 0<ν) (hr : 0<r) :
    passage C a ν r = scale C r*(6-four (z a r)) := by
  have infinity : Tendsto (width a ν) atTop atTop := by
    have h := (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id).const_mul_atTop (show 0<4*ν by positivity)
    exact tendsto_const_nhds.add_atTop h
  have tend : Tendsto (fun b => z (width a ν b) r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop infinity
  have fc : ContinuousAt four 0 := by unfold four;fun_prop
  have fin : Tendsto (fun b => scale C r*four (z (width a ν b) r)) atTop (𝓝 (scale C r*6)) := by
    have h := (fc.tendsto.comp tend).const_mul (scale C r)
    rwa [show four 0=6 by simp [four]] at h
  have pos (b : ℝ) (h : b ∈ Ioi (0:ℝ)) : 0≤power C ν (width a ν b) r := by
    have hs := positive ha hv (le_of_lt h)
    unfold power gradMass
    positivity
  have d := integral_Ioi_of_hasDerivAt_of_nonneg
    (passage_rate C hr (positive ha hv le_rfl)).continuousAt.continuousWithinAt
    (fun b hb => passage_rate C hr (positive ha hv (le_of_lt hb))) pos fin
  rw [passage,d,mul_sub,show width a ν 0=a by simp [width]]

theorem cap (k : ℝ) (ha : 0<a) (hv : 0<ν) (hr : 0<r) :
    0 ≤ passage (k*a) a ν r ∧
    passage (k*a) a ν r ≤ energy (k*a) a * (3*a^2/r^4) := by
  constructor
  · apply setIntegral_nonneg measurableSet_Ioi
    intro b hb
    have hs := positive ha hv (le_of_lt hb)
    unfold power gradMass
    positivity
  rw [total_passage _ ha hv hr, at_start _ ha]
  calc
    _ ≤ scale (k*a) r * 6 := by
      have n : 0≤four (z a r) := by unfold four z; positivity
      exact mul_le_mul_of_nonneg_left (by linarith) (by unfold scale;positivity)
    _ = _ := by unfold scale;ring

theorem nothing_crosses_in_limit (k : ℝ) (hv : 0<ν) (hr : 0<r) :
    Tendsto (fun a => passage (k*a) a ν r) (𝓝[>] 0) (𝓝 0) := by
  have h : ContinuousAt (fun a => π*k^2/8 * (3*a^2/r^4)) (0:ℝ) := by fun_prop
  have bound : Tendsto (fun a => π*k^2/8 * (3*a^2/r^4)) (𝓝[>] 0) (𝓝 0) := by
    simpa using h.continuousWithinAt (s := Ioi 0) |>.tendsto
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds bound
  · filter_upwards [self_mem_nhdsWithin] with a ha using (cap k ha hv hr).1
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [←at_start k ha]
  exact (cap k ha hv hr).2

theorem fixed_circle (C : ℝ) (ha : 0<a) (hv : 0<ν) (hr : 0<r) :
    0 ≤ passage C a ν r ∧ passage C a ν r ≤ energy C a * (3*a^2/r^4) := by
  have h := cap (C/a) ha hv hr
  rwa [div_mul_cancel₀ _ ha.ne'] at h

theorem cost {C target : ℝ} (ha : 0<a) (hv : 0<ν) (hr : 0<r)
    (delivered : target ≤ passage C a ν r) :
    target*r^4/(3*a^2) ≤ energy C a := by
  have h := delivered.trans (fixed_circle C ha hv hr).2
  rw [←mul_div_assoc] at h
  rw [div_le_iff₀ (by positivity)]
  exact (le_div_iff₀ (by positivity)).mp h

/-- No choice of strengths with bounded initial energy yields a
nonvanishing lifetime transfer through a fixed positive radius. -/
theorem bounded_family {M : ℝ} (F : ℝ → ℝ) (budget : ∀ x>0, energy (F x) x ≤ M)
    (hv : 0<ν) (hr : 0<r) :
    Tendsto (fun x => passage (F x) x ν r) (𝓝[>] 0) (𝓝 0) := by
  have h : ContinuousAt (fun x => M*(3*x^2/r^4)) (0:ℝ) := by fun_prop
  have b : Tendsto (fun x => M*(3*x^2/r^4)) (𝓝[>] 0) (𝓝 0) := by
    simpa using h.continuousWithinAt (s := Ioi 0) |>.tendsto
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds b
  · filter_upwards [self_mem_nhdsWithin] with x hx using (fixed_circle _ hx hv hr).1
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (fixed_circle _ hx hv hr).2.trans (mul_le_mul_of_nonneg_right (budget _ hx) (by positivity))

end RingLab
