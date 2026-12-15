import BrakePulse
import Mathlib.Analysis.Real.Pi.Bounds

/-! Energy removed by the extra force alone. No credit from the
unobstructed passage is added to the account. -/
noncomputable section
namespace RingLab.Brake
open Real Set MeasureTheory RingLab.Mixture

def draw (t : ℝ) :=
  ∫ r in Ioi (0:ℝ), 2*π*r^3 * spin t (r^2) * force t (r^2)
def work := ∫ t in (0:ℝ)..(1/50), draw t

theorem core_ok : Realized core := by
  refine ⟨Unit,inferInstance,fun _ => 1,fun _ => 1,fun _ => by norm_num,?_⟩
  funext t q; simp [core,g]

theorem state_eq (k : ℝ) : state k = classic + (-k) • core := by
  funext t q
  simp [state,sub_eq_add_neg]

theorem base_price {t : ℝ} (ht : 0≤t) :
    energyAt classic t = π/(8*(2+2*t)^2) ∧
    dot classic core t = π/(2*(3+4*t)^2) ∧
    energyAt core t = π/(8*(1+2*t)^2) := by
  have e : classic t = ω 1 (2+2*t) := by unfold classic width;congr 1;ring
  have n : core t = ω 1 (1+2*t) := by unfold core width;congr 1;ring
  have a : 0 < 2+2*t := by positivity
  have b : 0 < 1+2*t := by positivity
  unfold energyAt dot
  rw [e,n,(cross _ _ a a).2,(cross _ _ a b).2,(cross _ _ b b).2]
  exact ⟨by ring,by ring,by ring⟩

theorem draw_eq {t : ℝ} (ht : 0≤t) :
    draw t = π*rate t*(1/(3+4*t)^2 - amount t/(4*(1+2*t)^2)) := by
  have eq : draw t = 2*rate t*dot (state (amount t)) core t := by
    rw [draw,dot,pairing,←integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by unfold spin force;ring
  rw [eq,comm,state_eq,affine ht core_ok realized_classic core_ok,comm core classic,
      show dot core core t=energyAt core t from rfl,(base_price ht).2.1,(base_price ht).2.2]
  field_simp
  ring

theorem kinetic {t : ℝ} (ht : 0≤t) (k : ℝ) :
    energyAt (state k) t = π/(8*(2+2*t)^2) - k*π/(3+4*t)^2 + k^2*π/(8*(1+2*t)^2) := by
  rw [state_eq,expand ht realized_classic core_ok,
      (base_price ht).1,(base_price ht).2.1,(base_price ht).2.2]
  field_simp
  ring

theorem early_energy : energyAt (state (1/5)) 1 < 0.55*(π/128) := by
  rw [kinetic (by norm_num)];linarith [pi_pos]

private def floorPower (t : ℝ) := π*rate t*(1/(3+4*(1/50))^2 - amount t/4)
private def budget (t : ℝ) := π*(amount t/(3+4*(1/50))^2 - (amount t)^2/8)

private theorem floor_rate (t : ℝ) : HasDerivAt budget (floorPower t) t := by
  have h := amount_rate t
  convert ((h.div_const ((3+4*(1/50))^2)).fun_sub ((h.fun_pow 2).div_const 8)).const_mul π using 1
  all_goals first | rfl | (unfold floorPower;norm_num;ring)

private theorem floor_below (t : ℝ) (ht : t ∈ Icc (0:ℝ) (1/50)) :
    floorPower t ≤ draw t := by
  have r : 0≤rate t := mul_nonneg (by norm_num) (le_max_right ..)
  have p := ht.1
  have y : 1≤(1+2*t)^2 := by nlinarith
  rw [draw_eq p,floorPower]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sub_le_sub
  · apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact pow_le_pow_left₀ (by positivity) (by linarith [ht.2]) 2
  · exact div_le_div_of_nonneg_left (range p).1 (by norm_num) (by linarith)

theorem enough : 0.045 < 0.9 * work := by
  have cp : ContinuousOn floorPower (uIcc (0:ℝ) (1/50)) := by
    intro t _
    have a := (amount_rate t).continuousAt
    have b := rate_cont.continuousAt (x:=t)
    unfold floorPower
    apply ContinuousAt.continuousWithinAt
    fun_prop
  have cd : ContinuousOn draw (uIcc (0:ℝ) (1/50)) := by
    rw [uIcc_of_le (by norm_num : (0:ℝ)≤1/50)]
    apply ContinuousOn.congr (f:=fun t => π*rate t*(1/(3+4*t)^2 - amount t/(4*(1+2*t)^2)))
    · intro t ht
      have a := (amount_rate t).continuousAt
      have b := rate_cont.continuousAt (x:=t)
      have p := ht.1
      apply ContinuousAt.continuousWithinAt
      fun_prop (disch := positivity)
    exact fun _ ht => draw_eq ht.1
  have lower := intervalIntegral.integral_mono_on (μ:=volume) (by norm_num : (0:ℝ)≤1/50)
    cp.intervalIntegrable cd.intervalIntegrable floor_below
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => floor_rate t)
    cp.intervalIntegrable,budget,budget,terminal le_rfl,start] at lower
  unfold work
  linarith only [lower,pi_gt_d4]

#print axioms draw_eq
#print axioms early_energy
#print axioms enough
end RingLab.Brake
