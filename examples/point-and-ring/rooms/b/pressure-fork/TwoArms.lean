import StrictPressure
import Directed

/-! The two-link experiment with pressure bounds at 0, 1 and t, and
turns on [0,t] and [3,1+2t]. The reading at t is used from below. -/
noncomputable section
namespace RingLab.Fork
open Real
open RingLab.Mixture hiding residual
open RingLab.Gauge RingLab.Withdraw RingLab.Band

def weight (s : ℝ) := (widthAt s)^2/2
def residual (F : World) : Flow := classic+(-1:ℝ) • F.val
def error (F : World) (s : ℝ) := well (residual F) s
def dp (F : World) (s : ℝ) := reading s F - reading s original
def di (F : World) (s t : ℝ) := record s t F - record s t original
def mismatch (F : World) (t : ℝ) :=
  2*dp F 0+8*dp F 1-weight t*dp F t+di F 3 (Axis.matchTime t)-di F 0 t

theorem valid (F : World) : Realized (residual F) :=
  plus realized_classic (times (-1) F.property)

theorem weight_eq (s : ℝ) : weight s = 2*(1+s)^2 := by
  unfold weight widthAt
  ring

theorem balance (F : World) {s : ℝ} (hs : 0 ≤ s) :
    weight s*error F s + di F s (Axis.matchTime s) = weight s*dp F s := by
  have pos : 0 < widthAt s := by unfold widthAt; positivity
  rw [weight,error,residual,receipt hs,di,dp,normalized hs]
  field_simp
  ring

theorem compose (F : World) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    di F 0 s + di F s t = di F 0 t := by
  have a (G : World) : record 0 s G + record s t G = record 0 t G :=
    join G ⟨0,by norm_num⟩ ⟨s,hs⟩ ⟨t,ht⟩
  unfold di
  linarith only [a F,a original]

theorem identity (F : World) {t : ℝ} (ht : 0 ≤ t) :
    2*error F 0+8*error F 1-weight t*error F t = mismatch F t := by
  have a := balance F (by norm_num : (0:ℝ)≤0)
  have b := balance F (by norm_num : (0:ℝ)≤1)
  norm_num [weight,widthAt,Axis.matchTime] at a b
  have m : 0 ≤ Axis.matchTime t := by unfold Axis.matchTime; positivity
  unfold mismatch
  linarith only [a,b,balance F ht,compose F (by norm_num : (0:ℝ)≤1) (by norm_num : (0:ℝ)≤3),
    compose F ht m,compose F (by norm_num : (0:ℝ)≤3) m]

theorem residual_zero {F : World} (e : error F 0 = 0) : recovered F := by
  have h := valid F
  have z := Gauge.zero (by norm_num : (0:ℝ)≤0) h e
  intro s q hs hq
  have atTime := zero_slice h hs (Axis.zero_all h (by norm_num) hs z) hq
  apply sub_eq_zero.mp
  have w : classic s q - F.val s q = 0 := by
    simpa [residual,sub_eq_add_neg] using atTime
  linarith only [w]

theorem at_or_before {F : World} {t : ℝ} (ht : 1 ≤ t)
    (time : t ≤ √5-1) (report : mismatch F t ≤ 0) : recovered F := by
  have c : weight t ≤ 10 := by
    rw [weight_eq]
    have z : (1+t)^2 ≤ (√5)^2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤5)] at z
    linarith only [z]
  have a : error F t ≤ error F 0 := decreasing (valid F) (by norm_num) (by linarith)
  have b : error F t ≤ error F 1 := decreasing (valid F) (by norm_num) ht
  have p : 0 ≤ error F t := well_nonneg _ _
  have eq : error F 0 = error F t := by
    linarith only [a,b,mul_le_mul_of_nonneg_right c p,identity F (by linarith : 0≤t),report]
  exact residual_zero (no_plateau (valid F) (by norm_num) (by linarith : (0:ℝ)<t) eq)

theorem five {F : World} {t : ℝ} (ht : 1 ≤ t) (time : t ≤ √5-1)
    (p0 : reading 0 F ≤ reading 0 original)
    (p1 : reading 1 F ≤ reading 1 original)
    (pt : reading t original ≤ reading t F)
    (early : record 0 t original ≤ record 0 t F)
    (late : record 3 (Axis.matchTime t) F ≤ record 3 (Axis.matchTime t) original) :
    Located F := by
  apply at_band
  apply at_or_before ht time
  have z : 0 ≤ weight t := by unfold weight; positivity
  unfold mismatch dp di
  linarith only [p0,p1,mul_le_mul_of_nonneg_left pt z,early,late]

theorem uncertainty {F : World} {t : ℝ} (ht : 1 ≤ t) (last : t ≤ 3)
    (time : weight t ≤ 10) :
    (10-weight t)*error F 3 ≤ mismatch F t := by
  have a : error F t ≤ error F 0 := decreasing (valid F) (by norm_num) (by linarith)
  have b : error F t ≤ error F 1 := decreasing (valid F) (by norm_num) ht
  have c : error F 3 ≤ error F t := decreasing (valid F) (by linarith) last
  have w := mul_le_mul_of_nonneg_left c (sub_nonneg.mpr time)
  linarith only [a,b,w,identity F (by linarith : 0≤t)]

#print axioms valid
#print axioms weight_eq
#print axioms balance
#print axioms compose
#print axioms identity
#print axioms residual_zero
#print axioms at_or_before
#print axioms five
#print axioms uncertainty
end RingLab.Fork
