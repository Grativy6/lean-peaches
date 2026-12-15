import Mathlib.Tactic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.Trigonometric

/-! Bounds for the three experiments. Times are in the original physical
units. Writing both exponentials as powers keeps the interval checks small. -/
noncomputable section
namespace RingLab.Windows
open Real

def prior : ℝ := 17 * π / 450
def coord (t : ℝ) := 4 / (1+t)
def small (t : ℝ) := exp (-1 / (1+t))
def speed (t : ℝ) := (coord t)^2 * (small t)^2 / 32
def poly (x : ℝ) := 6 + 6*x + 3*x^2 + x^3
def charge (t : ℝ) := π/256 * (poly (coord t) * (small t)^4 - 142 * exp (-1)^4)

set_option maxHeartbeats 800000

private theorem at_start : 0.3678794 ≤ exp (-1) ∧ exp (-1) ≤ 0.3678795 := by
  have h := abs_le.mp (exp_bound (x := -1) (by norm_num) (n := 11) (by decide))
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  constructor <;> linarith

private theorem at_mid : 0.5647181 ≤ small 0.75 ∧ small 0.75 ≤ 0.5647182 := by
  unfold small
  have h := abs_le.mp (exp_bound (x := -1/(1+0.75)) (by norm_num) (n := 10) (by decide))
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
  constructor <;> linarith

private theorem at_early : 0.5414541 ≤ small 0.63 ∧ small 0.63 ≤ 0.5414542 := by
  unfold small
  have h := abs_le.mp (exp_bound (x := -1/(1+0.63)) (by norm_num) (n := 10) (by decide))
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
  constructor <;> linarith

private theorem at_late : 0.5841284 ≤ small 0.86 ∧ small 0.86 ≤ 0.5841285 := by
  unfold small
  have h := abs_le.mp (exp_bound (x := -1/(1+0.86)) (by norm_num) (n := 10) (by decide))
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
  constructor <;> linarith

private theorem shell {t l r u v a b : ℝ}
    (ht : 0 ≤ t) (hl : 0 < l) (h : l ≤ small t ∧ small t ≤ r)
    (hu : u ≤ (coord t)^2 * l^2 / 32)
    (hv : (coord t)^2 * r^2 / 32 ≤ v)
    (ha : a ≤ 3.141592/256 * (poly (coord t) * l^4 - 142 * 0.3678795^4))
    (hp : 0 < a)
    (hb : 3.141593/256 * (poly (coord t) * r^4 - 142 * 0.3678794^4) ≤ b) :
    (u ≤ speed t ∧ speed t ≤ v) ∧ (a ≤ charge t ∧ charge t ≤ b) := by
  have hc : 0 < coord t := by unfold coord; positivity
  have hn : 0 < poly (coord t) := by unfold poly; positivity
  have hs := hl.trans_le h.1
  have start := at_start
  have piL := pi_gt_d6.le
  have piU := pi_lt_d6.le
  have low : 0 < poly (coord t) * l^4 - 142 * 0.3678795^4 := by linarith
  have left : poly (coord t) * l^4 - 142 * 0.3678795^4 ≤
      poly (coord t) * (small t)^4 - 142 * exp (-1)^4 := by gcongr <;> tauto
  refine ⟨⟨hu.trans ?_,le_trans ?_ hv⟩,ha.trans ?_,le_trans ?_ hb⟩
  · unfold speed; gcongr; exact h.1
  · unfold speed; gcongr; exact h.2
  · exact mul_le_mul (by gcongr) left low.le (by positivity)
  · have := low.trans_le left
    unfold charge
    gcongr <;> tauto

theorem early :
    (0.05517 ≤ speed 0.63 ∧ speed 0.63 ≤ 0.05518) ∧
    (0.02458 ≤ charge 0.63 ∧ charge 0.63 ≤ 0.02459) := by
  apply shell (by norm_num) (by norm_num) at_early <;> norm_num [poly,coord]

theorem middle :
    (0.052066 ≤ speed 0.75 ∧ speed 0.75 ≤ 0.052067) ∧
    (0.02715 ≤ charge 0.75 ∧ charge 0.75 ≤ 0.02716) := by
  apply shell (by norm_num) (by norm_num) at_mid <;> norm_num [poly,coord]

theorem late :
    (0.04931 ≤ speed 0.86 ∧ speed 0.86 ≤ 0.04932) ∧
    (0.02912 ≤ charge 0.86 ∧ charge 0.86 ≤ 0.02913) := by
  apply shell (by norm_num) (by norm_num) at_late <;> norm_num [poly,coord]

private theorem trig {x l r a b c e : ℝ}
    (hx : l ≤ x ∧ x ≤ r) (h1 : 0 ≤ l) (h2 : r ≤ 1)
    (ha : a ≤ l - r^3/6 - r^5/100) (hb : r - l^3/6 + r^5/100 ≤ b)
    (pa : 0 ≤ a) (pc : 0 ≤ c) (pe : 0 ≤ e)
    (hc : c^2 + b^2 ≤ 1) (he : 1 ≤ e^2 + a^2) :
    (a ≤ sin x ∧ sin x ≤ b) ∧ (c ≤ cos x ∧ cos x ≤ e) := by
  obtain ⟨p,q⟩ := hx
  have pos := h1.trans p
  have w := q.trans h2
  have C := cos_nonneg_of_mem_Icc (show x ∈ Set.Icc (-(π/2)) (π/2) from
    ⟨by linarith [pi_gt_d2],by linarith [pi_gt_d2]⟩)
  have h := abs_le.mp (sin_bound (x:=x) (by rwa [abs_of_nonneg pos]))
  rw [abs_of_nonneg pos] at h
  have bound : a ≤ sin x ∧ sin x ≤ b := by
    constructor <;> linarith only [ha,hb,h,p,q,pow_le_pow_left₀ pos q 3,
      pow_le_pow_left₀ pos q 5,pow_le_pow_left₀ h1 p 3]
  refine ⟨bound, (sq_le_sq₀ pc C).mp ?_,(sq_le_sq₀ C pe).mp ?_⟩
  · linarith only [hc,sin_sq_add_cos_sq x,pow_le_pow_left₀ (pa.trans bound.1) bound.2 2]
  · linarith only [he,sin_sq_add_cos_sq x,pow_le_pow_left₀ pa bound.1 2]

theorem dial :
    (0.45665 ≤ sin (4*prior) ∧ sin (4*prior) ≤ 0.45715) ∧
    (0.88938 ≤ cos (4*prior) ∧ cos (4*prior) ≤ 0.88965) := by
  apply trig (l:=0.4747294) (r:=0.4747297)
  · unfold prior; constructor <;> linarith [pi_gt_d6,pi_lt_d6]
  all_goals norm_num

theorem lowerAngle :
    (0.35403 ≤ sin (4*0.0905) ∧ sin (4*0.0905) ≤ 0.35416) ∧
    (0.93518 ≤ cos (4*0.0905) ∧ cos (4*0.0905) ≤ 0.93524) := by
  apply trig ⟨le_rfl, le_rfl⟩ <;> norm_num

theorem upperAngle :
    (0.35470 ≤ sin (4*0.09068) ∧ sin (4*0.09068) ≤ 0.35483) ∧
    (0.93493 ≤ cos (4*0.09068) ∧ cos (4*0.09068) ≤ 0.93499) := by
  apply trig ⟨le_rfl, le_rfl⟩ <;> norm_num

theorem paidAngle :
    (0.34842 ≤ sin (4*0.089) ∧ sin (4*0.089) ≤ 0.34854) ∧
    (0.93729 ≤ cos (4*0.089) ∧ cos (4*0.089) ≤ 0.93734) := by
  apply trig ⟨le_rfl, le_rfl⟩ <;> norm_num

end RingLab.Windows
