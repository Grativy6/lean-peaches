import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-! Explicit invisible profiles for a retained hexagon. The coefficient
of sin(4t) is one half. Negating the profile gives the other sign. -/
noncomputable section
namespace RingLab.Opposite
open Real

def triangle (a t : ℝ) := sin (3*t) * (cos t - cos (2*t-3*a))

theorem triangle_spectrum (a t : ℝ) :
    triangle a t =
    (sin (4*t)+sin (2*t)-sin (5*t-3*a)-sin (t+3*a))/2 := by
  have h := sin_add_sin (4*t) (2*t)
  have k := sin_add_sin (5*t-3*a) (t+3*a)
  rw [show (4*t+2*t)/2=3*t by ring, show (4*t-2*t)/2=t by ring] at h
  rw [show (5*t-3*a+(t+3*a))/2=3*t by ring,
      show (5*t-3*a-(t+3*a))/2=2*t-3*a by ring] at k
  unfold triangle
  linarith

theorem triangle_old (a : ℝ) (n : ℕ) : triangle a (n*π/3) = 0 := by
  rw [triangle,show 3*(n*π/3) = n*π by ring,sin_nat_mul_pi,zero_mul]

theorem triangle_extra (a : ℝ) (n : ℕ) : triangle a (a+n*(2*π/3)) = 0 := by
  let t := a+n*(2*π/3)
  change triangle a t = 0
  rw [triangle,show 2*t-3*a = -t+n*(2*π) by unfold t; ring,
      cos_add_nat_mul_two_pi,cos_neg,sub_self,mul_zero]

/-- Interpolate cos a at a and zero at b and c, before
multiplication by the factor that vanishes on the old grid. -/
def patch (a b c t : ℝ) :=
  cos a / (sin (a-b) * sin (a-c)) * (sin (t-b)*sin (t-c))

def mask (a b c t : ℝ) :=
  sin (3*t)*(cos t - (patch a b c t + patch b c a t + patch c a b t))

theorem mask_old (a b c : ℝ) (n : ℕ) : mask a b c (n*π/3) = 0 := by
  rw [mask,show 3*(n*π/3) = n*π by ring,sin_nat_mul_pi,zero_mul]

private theorem select (a b c : ℝ) (p : sin (a-b) ≠ 0) (q : sin (a-c) ≠ 0) :
    mask a b c a = 0 := by
  simp [mask,patch,div_mul_cancel₀ _ (mul_ne_zero p q)]

theorem mask_three {a b c : ℝ} (ab : sin (a-b) ≠ 0) (ac : sin (a-c) ≠ 0)
    (bc : sin (b-c) ≠ 0) : mask a b c a = 0 ∧ mask a b c b = 0 ∧ mask a b c c = 0 := by
  have ba : sin (b-a) ≠ 0 := by rw [←neg_sub, sin_neg];exact neg_ne_zero.mpr ab
  have ca : sin (c-a) ≠ 0 := by rw [←neg_sub, sin_neg];exact neg_ne_zero.mpr ac
  have cb : sin (c-b) ≠ 0 := by rw [←neg_sub, sin_neg];exact neg_ne_zero.mpr bc
  refine ⟨select a b c ab ac,?_,?_⟩
  · convert select b c a bc ba using 1; unfold mask; ring
  · convert select c a b ca cb using 1; unfold mask; ring

/-- The correction only uses odd orders 1, 3, and 5. -/
theorem patch_spectrum (a b c t : ℝ) :
    sin (3*t)*patch a b c t = cos a/(sin (a-b)*sin (a-c)) *
      (cos (c-b)*sin (3*t)/2 - (sin (5*t-(b+c))+sin (t+(b+c)))/4) := by
  have h := sin_add_sin (5*t-(b+c)) (t+(b+c))
  rw [show (5*t-(b+c)+(t+(b+c)))/2=3*t by ring,
      show (5*t-(b+c)-(t+(b+c)))/2=2*t-(b+c) by ring] at h
  have prod (x y : ℝ) : sin x*sin y = (cos (x-y)-cos (x+y))/2 := by
    rw [cos_sub,cos_add];ring
  rw [patch,prod (t-b) (t-c),show t-b-(t-c)=c-b by ring,show t-b+(t-c)=2*t-(b+c) by ring]
  linear_combination (cos a/(sin (a-b)*sin (a-c)))/4 * h

#print axioms triangle_spectrum
#print axioms triangle_old
#print axioms triangle_extra
#print axioms mask_three
#print axioms patch_spectrum
end RingLab.Opposite
