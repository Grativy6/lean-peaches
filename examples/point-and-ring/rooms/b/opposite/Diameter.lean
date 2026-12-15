import Geometry
import Mathlib.Tactic
import Mathlib.Analysis.Real.Pi.Bounds

/-! Cancel any part of a profile that changes sign upon a half-turn.
Three old diameters and a fourth bought at t leave one scalar. -/
noncomputable section
namespace RingLab.Opposite
open Real RingLab.Frame

def weight (t : ℝ) := (1+2*cos (2*t))/3

def contrast (y : ℝ → ℝ) (t : ℝ) :=
  y t - (weight t * y 0 + weight (t-π/3) * y (π/3) + weight (t+π/3) * y (-(π/3)))

def avg (f : ℝ → ℝ) (t : ℝ) := (f t + f (t+π))/2

def signal (x : Profile) (g : ℝ → ℝ) (δ t : ℝ) := speed x (t+δ) + g (t+δ)

theorem cancel (x : Profile) {g : ℝ → ℝ} (odd : ∀ t, g (t+π) = -g t) (δ : ℝ) :
    avg (signal x g δ) = speed (rotate x δ) := by
  funext t
  rw [avg,signal,signal,show t+π+δ=t+δ+π by ring,odd,← rotated]
  unfold speed
  rw [show 2*(t+δ+π) = 2*(t+δ)+2*π by ring, cos_add_two_pi,sin_add_two_pi,
      show 4*(t+δ+π) = 4*(t+δ)+2*π+2*π by ring, cos_add_two_pi,cos_add_two_pi,
      sin_add_two_pi,sin_add_two_pi]
  ring

private theorem three (x : Profile) (t : ℝ) :
    weight t * speed x 0 + weight (t-π/3) * speed x (π/3) +
      weight (t+π/3) * speed x (-(π/3)) =
    x.c + (x.p+x.u/2)*cos (2*t) + (x.q-x.v/2)*sin (2*t) := by
  unfold weight speed
  rw [show 2*(t-π/3)=2*t-2*(π/3) by ring,show 2*(t+π/3)=2*t+2*(π/3) by ring,
      cos_sub,cos_add,show 4*(π/3)=π/3+π by ring]
  simp only [mul_zero,cos_zero,sin_zero,mul_neg,cos_neg,sin_neg,
             show 4*(π/3)=π/3+π by ring,cos_add_pi,sin_add_pi,
             cos_two_mul,sin_two_mul,cos_pi_div_three,sin_pi_div_three]
  ring_nf
  all_goals
    simp only [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    ring

theorem scalar (x : Profile) (δ t : ℝ) :
    contrast (speed (rotate x δ)) t = sin (3*t) * (rotate x (δ+t/4)).v := by
  rw [contrast,three]
  have a := cos_sub_cos (4*t) (2*t)
  have b := sin_add_sin (4*t) (2*t)
  rw [show (4*t+2*t)/2=3*t by ring,show (4*t-2*t)/2=t by ring] at a b
  unfold speed rotate
  rw [show 4*(δ+t/4)=4*δ+t by ring,sin_add,cos_add]
  linear_combination (x.u*cos (4*δ)+x.v*sin (4*δ))/2*a +
    (x.v*cos (4*δ)-x.u*sin (4*δ))/2*b

theorem diameter (x : Profile) {g : ℝ → ℝ} (odd : ∀ t, g (t+π) = -g t) (δ t : ℝ) :
    contrast (avg (signal x g δ)) t = sin (3*t) * (rotate x (δ+t/4)).v := by
  rw [cancel x odd,scalar]

#print axioms diameter
end RingLab.Opposite
