import DriftBank

/-! Exact rational barriers for the integral at loss rate 5/4.
The polynomial multiplies instantaneous power. The two certificates
use nonnegative powers of t and 3/4-t throughout the interval. -/
noncomputable section
namespace RingLab.Drift
open Real Set RingLab.Leak

def shape (t : ℝ) := t - 0.111*t^2 + 0.862*t^3 - 1.148*t^4 + 0.786*t^5 - 0.242*t^6
def slope (t : ℝ) := 1 - 0.222*t + 2.586*t^2 - 4.592*t^3 + 3.93*t^4 - 1.452*t^5
def multiplier (t : ℝ) :=
  slope t + (1-10*t+5*t^2)*shape t/(4*(1+t)^2)

private theorem shape_rate (t : ℝ) : HasDerivAt shape (slope t) t := by
  unfold shape slope
  convert (((((hasDerivAt_id' t).sub (((hasDerivAt_id' t).fun_pow 2).const_mul 0.111)).add
    (((hasDerivAt_id' t).fun_pow 3).const_mul 0.862)).sub
    (((hasDerivAt_id' t).fun_pow 4).const_mul 1.148)).add
    (((hasDerivAt_id' t).fun_pow 5).const_mul 0.786)).sub
    (((hasDerivAt_id' t).fun_pow 6).const_mul 0.242) using 1
  all_goals first | rfl | (norm_num; ring)

set_option maxHeartbeats 1200000 in
theorem bounds {t : ℝ} (lo : 0≤t) (hi : t≤3/4) :
    0.996 ≤ multiplier t ∧ multiplier t ≤ 1.004 := by
  have h : 0 ≤ 3/4-t := sub_nonneg.mpr hi
  have p : 0 < 6561000*4*(1+t)^2 := by positivity
  constructor
  · apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_left _ p
    rw [show (multiplier t-0.996)*(6561000*4*(1+t)^2) =
      1048576*(3/4-t)^8 +
      15466496*t^1*(3/4-t)^7 +
      22614016*t^2*(3/4-t)^6 +
      101961728*t^3*(3/4-t)^5 +
      203173120*t^4*(3/4-t)^4 +
      133508096*t^5*(3/4-t)^3 +
      43744864*t^6*(3/4-t)^2 +
      30397928*t^7*(3/4-t)^1 +
      2814862*t^8 by
        unfold multiplier shape slope;field_simp;ring]
    positivity
  · apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_left _ p
    rw [show (1.004-multiplier t)*(6561000*4*(1+t)^2) =
      1048576*(3/4-t)^8 +
      4456448*t^1*(3/4-t)^7 +
      59305984*t^2*(3/4-t)^6 +
      88616960*t^3*(3/4-t)^5 +
      71422720*t^4*(3/4-t)^4 +
      117625856*t^5*(3/4-t)^3 +
      98730400*t^6*(3/4-t)^2 +
      15477272*t^7*(3/4-t)^1 +
      3607666*t^8 by
        unfold multiplier shape slope;field_simp;ring]
    positivity

theorem plain (t : ℝ) :
    flow t = π * exp (-4/(1+t))/(1+t)^5 := by
  unfold flow power gradMass z
  rw [show width 2 (1/2) t=2*(1+t) by unfold width;ring]
  by_cases hz : 1+t=0
  · simp [hz]
  rw [show -(2*(2:ℝ)^2/(2*(1+t)))= -4/(1+t) by field_simp;ring]
  field_simp

private theorem flow_rate {t : ℝ} (h : 0≤t) :
    HasDerivAt flow (-(1+5*t)/(1+t)^2 * flow t) t := by
  have w : 0 < 1+t := by linarith
  have a := (hasDerivAt_id' t).const_add 1
  have b := (((hasDerivAt_const t (-4:ℝ)).fun_div a w.ne').exp.const_mul π).fun_div
    (a.fun_pow 5) (pow_ne_zero _ w.ne')
  rw [show flow = fun x => π * exp (-4/(1+x))/(1+x)^5 from funext plain]
  convert b using 1 <;> first | rfl | (norm_num;field_simp;ring)

private def gap (k t : ℝ) := exp (1.25*t)*(k*bank 1.25 t - shape t*flow t)

private theorem gap_deriv (k : ℝ) {t : ℝ} (h : 0≤t) :
    HasDerivAt (gap k) (exp (1.25*t)*flow t*(k-multiplier t)) t := by
  have a : HasDerivAt (bank 1.25) (flow t - 1.25*bank 1.25 t) t :=
    Leak.balance _ _ (by norm_num) (by norm_num) (by norm_num) h
  have b := ((hasDerivAt_id' t).const_mul 1.25).exp.fun_mul
    ((a.const_mul k).fun_sub ((shape_rate t).fun_mul (flow_rate h)))
  have p : 0 < 1+t := by linarith
  convert b using 1 <;> first | rfl | (unfold multiplier;field_simp;ring)

theorem bracket {t : ℝ} (lo : 0≤t) (hi : t≤3/4) :
    0.996*bank 1.25 t ≤ shape t*flow t ∧ shape t*flow t ≤ 1.004*bank 1.25 t := by
  have continuous (k : ℝ) : ContinuousOn (gap k) (Icc 0 t) :=
    fun x hx => (gap_deriv k hx.1).continuousAt.continuousWithinAt
  have diff (k : ℝ) : DifferentiableOn ℝ (gap k) (interior (Icc 0 t)) :=
    fun x hx => (gap_deriv k (interior_subset hx).1).differentiableAt.differentiableWithinAt
  have pos {x : ℝ} (h : 0≤x) : 0≤exp (1.25*x)*flow x := by rw [plain];positivity
  have low : AntitoneOn (gap 0.996) (Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc ..) (continuous _) (diff _) ?_
    intro x hx
    obtain ⟨l,r⟩ := interior_subset hx
    rw [(gap_deriv _ l).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (pos l) (sub_nonpos.mpr (bounds l (r.trans hi)).1)
  have high : MonotoneOn (gap 1.004) (Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc ..) (continuous _) (diff _) ?_
    intro x hx
    obtain ⟨l,r⟩ := interior_subset hx
    rw [(gap_deriv _ l).deriv]
    exact mul_nonneg (pos l) (sub_nonneg.mpr (bounds l (r.trans hi)).2)
  have z (k : ℝ) : gap k 0=0 := by simp [gap,bank,Leak.empty,shape]
  have a := low ⟨le_rfl,lo⟩ ⟨lo,le_rfl⟩ lo
  have b := high ⟨le_rfl,lo⟩ ⟨lo,le_rfl⟩ lo
  rw [z,gap] at a b
  exact ⟨sub_nonpos.mp (nonpos_of_mul_nonpos_right a (exp_pos _)),
    sub_nonneg.mp (nonneg_of_mul_nonneg_right b (exp_pos _))⟩

#print axioms bounds
#print axioms bracket
end RingLab.Drift
