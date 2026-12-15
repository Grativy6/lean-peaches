import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-! A planar velocity field at a fixed squared width s. q denotes radius squared.
The zero amplitude is allowed for the limit. A crest needs nonzero amplitude. -/
noncomputable section
namespace RingLab
open Real Set

def width (a ν t : ℝ) := a + 4 * ν * t
def ω (C s q : ℝ) := C / s^2 * Real.exp (-q/s)
def u (C s x y : ℝ) := -y * ω C s (x^2+y^2)
def v (C s x y : ℝ) :=  x * ω C s (x^2+y^2)
def p (C s x y : ℝ) := -s / 4 * (ω C s (x^2+y^2))^2
def speedSq (C s q : ℝ) := q * (ω C s q)^2
def peakSq (C s : ℝ) := s/2 * (C/s^2)^2 * exp (-1)
def energy (C s : ℝ) := π*C^2/(8*s^2)
def gradMass (C s : ℝ) := π*C^2 / s^3

variable {C s q : ℝ}

theorem positive {a ν t : ℝ} (ha : 0 < a) (hv : 0 < ν) (ht : 0 ≤ t) :
    0 < width a ν t := by unfold width; positivity

theorem radial (C s x y : ℝ) : x*u C s x y + y*v C s x y = 0 := by
  unfold u v; ring

theorem speed (C s x y : ℝ) : u C s x y ^2 + v C s x y ^2 =
    speedSq C s (x^2+y^2) := by unfold speedSq u v; ring

theorem square (C s q : ℝ) : ω C s q ^ 2 = (C/s^2)^2 * exp (-(2*q/s)) := by
  rw [ω,mul_pow, sq (exp _),←exp_add]
  congr 2
  ring

theorem crest (C : ℝ) (hs : 0 < s) : speedSq C s (s/2) = peakSq C s := by
  rw [speedSq,square,show -(2*(s/2)/s) = (-1 : ℝ) by field_simp]
  unfold peakSq; ring

/-- A strict maximum, even compared with the origin. -/
theorem unique (hs : 0 < s) (hc : C ≠ 0) (m : q ≠ s/2) :
    speedSq C s q < speedSq C s (s/2) := by
  have ne : (2*q/s - 1) ≠ 0 := by
    intro h
    have eq := (div_eq_iff hs.ne').mp (sub_eq_zero.mp h)
    exact m (by linarith)
  have key : 2*q/s < exp (2*q/s-1) := by linarith [Real.add_one_lt_exp ne]
  have w := mul_lt_mul_of_pos_right key (exp_pos (-(2*q/s)))
  rw [←exp_add,show 2*q/s-1 + -(2*q/s) = (-1:ℝ) by ring] at w
  have good : 0 < s/2 * (C/s^2)^2 := by positivity
  rw [crest C hs, speedSq, square, peakSq]
  calc
    _ = s/2 * (C/s^2)^2 * (2*q/s * exp (-(2*q/s))) := by field_simp
    _ < _ := mul_lt_mul_of_pos_left w good

theorem peak_price (C : ℝ) (hs : 0 < s) :
    energy C s = π * exp 1 * (s/2) * peakSq C s / 2 := by
  unfold energy peakSq
  rw [Real.exp_neg]
  field_simp
  ring

/-- A tracer solution in Cartesian coordinates keeps its squared radius. -/
theorem tracer {t : ℝ} {X Y : ℝ → ℝ} {S : ℝ → ℝ} (c : ℝ) (ht : 0≤t)
    (hx : ∀ b ∈ Icc 0 t, HasDerivAt X (u c (S b) (X b) (Y b)) b)
    (hy : ∀ b ∈ Icc 0 t, HasDerivAt Y (v c (S b) (X b) (Y b)) b) :
    X t ^ 2 + Y t ^ 2 = X 0 ^ 2 + Y 0 ^ 2 := by
  have h (b : ℝ) (hb : b ∈ Icc 0 t) : HasDerivAt (fun z => X z ^ 2 + Y z ^ 2) 0 b := by
    have hh := ((hx b hb).fun_pow 2).add ((hy b hb).fun_pow 2)
    norm_num at hh
    simp only [u,v] at hh
    ring_nf at hh
    exact hh
  exact constant_of_has_deriv_right_zero
    (fun b hb => (h b hb).continuousAt.continuousWithinAt)
    (fun b hb => (h b (Ico_subset_Icc_self hb)).hasDerivWithinAt) t ⟨ht,le_rfl⟩

end RingLab
