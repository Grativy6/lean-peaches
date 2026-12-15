import TwoBills

/-! A distributed drag pulse on the reference swirl. Time is measured
in the board's units. Use viscosity 1/2 and a narrower Gaussian of
initial squared width 1 to prescribe the extra azimuthal force. -/
noncomputable section
namespace RingLab.Brake
open Real Set MeasureTheory RingLab.Mixture

def rate (t : ℝ) := 20 * max (1-50*t) 0
def amount (t : ℝ) := ∫ s in (0:ℝ)..t, rate s
def core (t : ℝ) := ω 1 (width 1 (1/2) t)
def state (k t q : ℝ) := classic t q-k*core t q
def spin (t q : ℝ) := state (amount t) t q
def u (t x y : ℝ) := -y*spin t (x^2+y^2)
def v (t x y : ℝ) := x*spin t (x^2+y^2)
def force (t q : ℝ) := rate t * core t q

theorem rate_cont : Continuous rate := by unfold rate;fun_prop

theorem amount_rate (t : ℝ) : HasDerivAt amount (rate t) t :=
  intervalIntegral.integral_hasDerivAt_right (rate_cont.intervalIntegrable _ _)
    rate_cont.stronglyMeasurable.stronglyMeasurableAtFilter rate_cont.continuousAt

theorem start : amount 0=0 := by simp [amount]

theorem on (t : ℝ) (lo : 0≤t) (hi : t≤1/50) : amount t = 20*t-500*t^2 := by
  have d (x : ℝ) (h : x∈uIcc 0 t) :
      HasDerivAt (fun r : ℝ => 20*r-500*r^2) (rate x) x := by
    rw [uIcc_of_le lo] at h
    have eq : rate x = 20*(1-50*x) := by
      rw [rate,max_eq_left (by linarith [h.2])]
    rw [eq]
    convert ((hasDerivAt_id' x).const_mul 20).fun_sub
      (((hasDerivAt_id' x).fun_pow 2).const_mul 500) using 1 <;> first | rfl | (norm_num;ring)
  rw [amount,intervalIntegral.integral_eq_sub_of_hasDerivAt d (rate_cont.intervalIntegrable ..)]
  ring

theorem off {t : ℝ} (ht : 1/50 ≤ t) : rate t = 0 := by
  rw [rate,max_eq_right (by linarith),mul_zero]

theorem terminal {t : ℝ} (ht : 1/50 ≤ t) : amount t = 1/5 := by
  have e : (∫ x in (1/50:ℝ)..t, rate x) = (∫ _ in (1/50:ℝ)..t, (0:ℝ)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le ht] at hx
    exact off hx.1
  have h : amount (1/50) + (∫ x in (1/50:ℝ)..t, rate x) = amount t :=
    intervalIntegral.integral_add_adjacent_intervals (rate_cont.intervalIntegrable ..)
      (rate_cont.intervalIntegrable ..)
  rw [←h,e,on _ (by norm_num) le_rfl];norm_num

theorem range {t : ℝ} (ht : 0≤t) : 0≤amount t ∧ amount t≤1/5 := by
  rcases le_total t (1/50) with h|h
  · rw [on t ht h]
    constructor <;> nlinarith [sq_nonneg (t-1/50)]
  rw [terminal h];norm_num

def coeff (k : ℝ) : Fin 2 → ℝ := ![1,-k]
def initial : Fin 2 → ℝ := ![2,1]

theorem widths (i : Fin 2) : 0 < initial i := by fin_cases i <;> norm_num [initial]

theorem frozen (k t q : ℝ) : g (coeff k) initial (1/2) t q = state k t q := by
  simp [g,Fin.sum_univ_succ,coeff,initial,state,classic,core,ω]
  ring

theorem realize (k : ℝ) : Realized (state k) := by
  exact ⟨Fin 2,inferInstance,coeff k,initial,widths,funext fun t => funext fun q => (frozen k t q).symm⟩

theorem post {t : ℝ} (ht : 1/50 ≤ t) : spin t = state (1/5) t := by
  funext q;rw [spin,terminal ht]

theorem passive {t q : ℝ} (ht : 0≤t) (hq : 0≤q) :
    0 < spin t q ∧ 0 ≤ force t q := by
  have a := positive (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1/2) ht
  have b := positive (by norm_num : (0:ℝ)<2) (by norm_num : (0:ℝ)<1/2) ht
  have p : 0<core t q := by unfold core ω;positivity
  have r : 0<classic t q := by unfold classic ω;positivity
  have top : core t q ≤ 4*classic t q := by
    unfold core classic ω
    rw [←mul_assoc]
    apply mul_le_mul _ _ (exp_pos _).le (by positivity)
    · field_simp
      unfold width
      nlinarith
    · apply exp_le_exp.mpr
      rw [div_le_div_iff₀ a b]
      unfold width
      nlinarith
  have h := mul_le_mul_of_nonneg_right (range ht).2 p.le
  refine ⟨?_,mul_nonneg (mul_nonneg (by norm_num) (le_max_right ..)) p.le⟩
  unfold spin state
  linarith

theorem drag {t q : ℝ} (ht : 0≤t) (hq : 0≤q) :
    ∃ k : ℝ, 0 ≤ k ∧ force t q = k * spin t q := by
  obtain ⟨p,h⟩ := passive ht hq
  exact ⟨force t q/spin t q, div_nonneg h p.le,(div_mul_cancel₀ _ p.ne').symm⟩

#print axioms amount_rate
#print axioms terminal
#print axioms passive
end RingLab.Brake
