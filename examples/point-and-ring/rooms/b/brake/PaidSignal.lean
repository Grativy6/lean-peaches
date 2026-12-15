import BrakeWork
import Support
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Apply the previous single-reading exclusion rule at its more
sensitive location. The post-pulse energy cap is rescaled too. -/
noncomputable section
namespace RingLab.Brake
open Real RingLab.Mixture
open scoped RealInnerProductSpace

def sample (F : Flow) := 1.9291 * F 1.75 (1.9291^2)
def error : ℝ := 0.00075 / √0.045

set_option maxHeartbeats 800000 in
theorem signals : 0.032417 < sample classic ∧ sample classic < 0.03242 ∧
    0.04166 < sample core ∧ sample core < 0.041666 := by
  have a := abs_le.mp (exp_bound (x:= -(1.9291^2)/5.5) (by norm_num) (n:=8) (by decide))
  have b := abs_le.mp (exp_bound (x:= -(1.9291^2)/4.5) (by norm_num) (n:=8) (by decide))
  norm_num [Finset.sum_range_succ,Nat.factorial,sample,classic,core,width,ω] at a b ⊢
  constructor
  · linarith only [a]
  refine ⟨?_,?_,?_⟩
  · linarith only [a]
  · linarith only [b]
  · linarith only [b]

theorem actual : 0.02408 < sample spin ∧ sample spin < 0.02409 := by
  have h : sample spin = sample classic - sample core/5 := by
    unfold sample
    rw [post (by norm_num : (1/50:ℝ)≤1.75),state]
    ring
  constructor <;> linarith only [h,signals]

theorem accuracy : error < 0.003536 := by
  rw [error,div_lt_iff₀ (by positivity),←sq_lt_sq₀ (by norm_num) (by positivity),
      mul_pow,sq_sqrt (by norm_num)]
  norm_num

theorem passes {y : ℝ} (h : |y-sample spin|≤error) : 0.02054 < y := by
  linarith only [accuracy,(abs_le.mp h).1,actual.1]

theorem inferred {F : Flow} {y : ℝ} (h : |y-sample F|≤error) (ok : 0.02054 ≤ y) :
    0.524 < sample F/sample classic := by
  have pos : 0<sample classic := by linarith [signals]
  rw [lt_div_iff₀ pos]
  linarith only [accuracy,ok,(abs_le.mp h).2,signals.2.1]

/-- The normalized upper bound on the meter norm and the continuum
comparison rows come from the separate one-probe interval certificate. -/
theorem gate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Flow} {y : ℝ} {L Q X : E}
    (budget : energyAt F 1 ≤ 0.55*(π/128))
    (report : |y-sample F|≤error) (measured : |y-sample spin|≤error)
    (rep : ⟪L,X⟫ = sample F/sample classic)
    (mass : ‖X‖^2 = energyAt F 1/(π/128)) (cost : ‖L‖^2 ≤ 1.02568)
    (pos : 0 < ⟪L,Q⟫) (gap : 0.53348*‖Q‖^2 < ⟪L,Q⟫^2) : 0 < ⟪Q,X⟫ := by
  have s := inferred report (passes measured).le
  rw [← rep] at s
  have price : ‖X‖^2 ≤ 0.55 := by
    rw [mass,div_le_iff₀ (by positivity)]
    exact budget
  by_contra! bad
  have h := Outside.support pos gap bad (by linarith)
  have k := mul_le_mul_of_nonneg_right cost (sq_nonneg ‖X‖)
  linarith only [pow_le_pow_left₀ (by norm_num) s.le 2,h,k,price]

theorem paid_and_measured :
    0.045 < 0.9 * work ∧ energyAt (state (1/5)) 1 < 0.55*(π/128) ∧
    ∀ y, |y-sample spin| ≤ error → 0.02054 < y :=
  ⟨enough,early_energy,fun _ h => passes h⟩

#print axioms signals
#print axioms gate
#print axioms paid_and_measured
end RingLab.Brake
