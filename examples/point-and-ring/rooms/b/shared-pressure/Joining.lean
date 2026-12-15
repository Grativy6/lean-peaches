import LateLoss

/-! Two individually inconclusive pressure experiments can jointly identify
the entire reference field. Use the actual discrepancy and measurements. -/
noncomputable section
namespace RingLab.SharedPressure
open Real Set RingLab.Mixture RingLab.Gauge RingLab.Band RingLab.Fork RingLab.Withdraw
variable {a b : ℝ} {F : World}

def factor (a b : ℝ) := 1+3*(b-a)*weight b
def gain (a b : ℝ) := weight b*(1-3/8*(b-a))-weight a
def score (F : World) (a b : ℝ) := factor a b * mismatch F a - mismatch F b

theorem positive_gain (start : 1<a) (ord : a<b) (last : b≤3) : 0 < gain a b := by
  have h : 0 < (3-b)*(3*b+7)+8*(a-1) := by
    have z : 0 ≤ (3-b)*(3*b+7) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  rw [gain,weight_eq,weight_eq,
    show 2*(1+b)^2*(1-3/8*(b-a))-2*(1+a)^2 =
      (b-a)/4*((3-b)*(3*b+7)+8*(a-1)) by ring]
  exact mul_pos (by linarith) h

theorem lower_bound (F : World) (start : 1<a) (short : a≤5/4)
    (ord : a<b) (last : b≤3) :
    gain a b * error F a ≤ score F a b := by
  have ha : 0 ≤ a := by linarith
  have hb : 0 ≤ b := by linarith
  have w : weight a ≤ 81/8 := by
    rw [weight_eq]
    have h : (1+a)^2 ≤ (1+5/4:ℝ)^2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith only [h]
  have late : error F a - error F b ≤ 6*(b-a)*(error F 0 - error F 1) :=
    late_loss (Fork.valid F) start.le ord last
  have early : error F a ≤ error F 1 := decreasing (Fork.valid F) (by norm_num) start.le
  have e : 0 ≤ error F a := well_nonneg _ _
  have price : 2*(error F 0 - error F 1) ≤ mismatch F a + error F a/8 := by
    linarith only [Fork.identity F ha,early,mul_le_mul_of_nonneg_right w e]
  have gap : (1-3/8*(b-a))*error F a ≤ error F b+3*(b-a)*mismatch F a := by
    linarith only [late,mul_le_mul_of_nonneg_left price (sub_pos.mpr ord).le]
  have k := mul_le_mul_of_nonneg_left gap (show 0 ≤ weight b by unfold weight;positivity)
  rw [gain,score,factor]
  linarith only [k,Fork.identity F ha,Fork.identity F hb]

theorem forces (start : 1<a) (short : a≤5/4) (ord : a<b) (last : b≤3)
    (paid : score F a b ≤ 0) : recovered F := by
  have z : error F a = 0 := le_antisymm
    (nonpos_of_mul_nonpos_right ((lower_bound F start short ord last).trans paid)
      (positive_gain start ord last)) (well_nonneg _ _)
  have ha : 0 ≤ a := by linarith
  have energy := Gauge.zero ha (Fork.valid F) z
  intro t q ht hq
  have u := zero_slice (Fork.valid F) ht (Axis.zero_all (Fork.valid F) ha ht energy) hq
  have v : classic t q - F.val t q = 0 := by
    simpa [Fork.residual,sub_eq_add_neg] using u
  linarith only [v]

theorem joined (start : 1<a) (short : a≤5/4) (ord : a<b) (last : b≤3)
    (first : mismatch F a ≤ 0) (second : 0 ≤ mismatch F b) : Located F := by
  have fb : 0 ≤ factor a b := by
    unfold factor weight
    exact add_nonneg (by norm_num) (mul_nonneg
      (mul_nonneg (by norm_num) (sub_pos.mpr ord).le) (by positivity))
  apply at_band
  apply forces start short ord last
  rw [score]
  exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos fb first).trans second)

def eight (F : World) :=
  81*dp F 0 + 324*dp F 1 - 6723/16*dp F (5/4) + 18*dp F 2 +
    83/2*(di F 3 (7/2)-di F 0 (5/4)) + di F 0 2 - di F 3 5

theorem eight_eq (F : World) : score F (5/4) 2 = eight F := by
  norm_num [eight,score,factor,mismatch,weight,widthAt,Axis.matchTime]
  ring

theorem eight_lower (F : World) : 45/16 * error F (5/4) ≤ eight F := by
  have h := lower_bound F (by norm_num : (1:ℝ)<5/4) le_rfl
    (by norm_num : (5/4:ℝ)<2) (by norm_num)
  rw [eight_eq,show gain (5/4) 2 = 45/16 by norm_num [gain,weight,widthAt]] at h
  exact h

theorem eight_restore (paid : eight F ≤ 0) : recovered F := by
  rw [← eight_eq] at paid
  exact forces (by norm_num) le_rfl (by norm_num) (by norm_num) paid

theorem eight_band
    (p0 : dp F 0 ≤ 0) (p1 : dp F 1 ≤ 0)
    (pa : 0 ≤ dp F (5/4)) (pb : dp F 2 ≤ 0)
    (a1 : 0 ≤ di F 0 (5/4)) (a2 : di F 3 (7/2) ≤ 0)
    (b1 : di F 0 2 ≤ 0) (b2 : 0 ≤ di F 3 5) : Located F := by
  apply at_band
  apply eight_restore
  unfold eight
  linarith

#print axioms positive_gain
#print axioms lower_bound
#print axioms forces
#print axioms joined
#print axioms eight_eq
#print axioms eight_lower
#print axioms eight_restore
#print axioms eight_band
end RingLab.SharedPressure
