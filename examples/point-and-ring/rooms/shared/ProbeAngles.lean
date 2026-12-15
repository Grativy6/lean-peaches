import SharedRead
import Mathlib.Analysis.Real.Pi.Bounds

/-! A rational certificate for the four trigonometric bounds.
All angles in this file are radians. -/
noncomputable section
namespace RingLab.Shared
open Real

def lower (t s c : ℝ) := s ≤ sin t ∧ c ≤ cos t

theorem half_step {t s c u v : ℝ} (h : lower t s c)
    (hs : 0≤s) (hc : 0≤c) (a : u ≤ 2*s*c) (b : v ≤ 2*c*c-1) :
    lower (2*t) u v := by
  unfold lower
  rw [sin_two_mul,cos_two_mul]
  refine ⟨a.trans (mul_le_mul (by gcongr; exact h.1) h.2 hc
    (mul_nonneg (by norm_num) (hs.trans h.1))),b.trans ?_⟩
  have hh := pow_le_pow_left₀ hc h.2 2
  linarith

theorem start {l t r s c : ℝ} (lo : l≤t) (hi : t≤r) (hp : 0≤l) (small : r≤1)
    (a : s ≤ l-r^3/6-r^5/100) (b : c ≤ 1-r^2/2-r^4*(5/96)) : lower t s c := by
  have ht := hp.trans lo
  have x : |t|≤1 := by rw [abs_of_nonneg ht];exact hi.trans small
  have p := (abs_le.mp (sin_bound x)).1
  have q := (abs_le.mp (cos_bound x)).1
  rw [abs_of_nonneg ht] at p q
  constructor
  · linarith [pow_le_pow_left₀ ht hi 3,pow_le_pow_left₀ ht hi 5]
  linarith [pow_le_pow_left₀ ht hi 2,pow_le_pow_left₀ ht hi 4]

theorem near_bounds : lower (2531*π/9000) 0.77293 0.63441 := by
  let t := (2531*π/9000)/32
  have h0 : lower t 0.027605413 0.999618843 :=
    start (l:=0.02760892136) (r:=0.02760893015) (by unfold t;linarith [pi_gt_d6])
      (by unfold t;linarith [pi_lt_d6]) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have h1 := half_step (u:=0.055189781) (v:=0.998475662) h0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := half_step (u:=0.110211306) (v:=0.993907295) h1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := half_step (u:=0.219079641) (v:=0.975703422) h2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := half_step (u:=0.42751351) (v:=0.903994335) h3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := half_step (u:=0.77293) (v:=0.63441) h4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rwa [show 2*(2*(2*(2*(2*(t)))))=2531*π/9000 by unfold t;ring] at h5

theorem far_bounds : lower (848*π/9000) 0.29170 0.95649 := by
  let t := (848*π/9000)/8
  have h0 : lower t 0.036992528 0.999315365 :=
    start (l:=0.03700097244) (r:=0.03700098423) (by unfold t;linarith [pi_gt_d6])
      (by unfold t;linarith [pi_lt_d6]) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have h1 := half_step (u:=0.073934403) (v:=0.997262397) h0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := half_step (u:=0.147463999) (v:=0.989064576) h1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := half_step (u:=0.29170) (v:=0.95649) h2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rwa [show 2*(2*(2*(t)))=848*π/9000 by unfold t;ring] at h3

end RingLab.Shared
