import QuarterTurn
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

noncomputable section
namespace Turned
open QuarterTurn

def interpret (t s : ℝ) (v : C) : ℝ := v.1 + v.2.1*t + v.2.2*s
def readQ (t s : ℝ) (v : Q) : ℝ := v.1 + v.2.1*t + v.2.2.1*s + v.2.2.2*t*s

theorem read_plus (t s : ℝ) (x y : C) :
    interpret t s (plus x y) = interpret t s x + interpret t s y := by
  simp only [interpret, plus, Int.cast_add]
  ring

theorem read_negative (t s : ℝ) (x : C) :
    interpret t s (neg x) = -interpret t s x := by
  simp only [interpret, neg, Int.cast_neg]
  ring

theorem read_square (t s : ℝ) (ht : t^2 = t+1) (hs : s^2 = 10-4*t) (x : C) :
    interpret t s x ^ 2 = readQ t s (sq x) := by
  simp only [interpret, readQ, QuarterTurn.sq, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_ofNat]
  linear_combination (x.2.1:ℝ)^2 * ht + (x.2.2:ℝ)^2 * hs

theorem read_sum (t s : ℝ) (x y : Q) :
    readQ t s (addQ x y) = readQ t s x + readQ t s y := by
  simp only [readQ, addQ, Int.cast_add]
  ring

theorem read_norm (t s : ℝ) (ht : t^2 = t+1) (hs : s^2 = 10-4*t) (x : V) :
    readQ t s (mag x) = interpret t s x.1 ^ 2 +
      (interpret t s x.2.1 ^ 2 + interpret t s x.2.2 ^ 2) := by
  rw [mag, read_sum, read_sum, read_square _ _ ht hs, read_square _ _ ht hs, read_square _ _ ht hs]

/-- If the three cube directions give signs on all corners, at most
one can be nonzero. There is a dodecahedral rectangle avoiding it. -/
theorem no_two_levels (x y z a b : ℝ)
    (A : (x+y+z)^2 = 1) (B : (x+y-z)^2 = 1)
    (C₁ : (x-y+z)^2 = 1) (D : (x-y-z)^2 = 1)
    (P : (a*x+b*y)^2 = 1) (Q₁ : (a*y+b*z)^2 = 1)
    (R : (a*z+b*x)^2 = 1) : False := by
  have hxy : x*y = 0 := by linarith
  have hxz : x*z = 0 := by linarith
  have hyz : y*z = 0 := by linarith
  rcases mul_eq_zero.mp hxy with hx | hy
  · rcases mul_eq_zero.mp hyz with hy | hz
    · simp [hx,hy] at P
    · simp [hx,hz] at R
  · rcases mul_eq_zero.mp hxz with hx | hz
    · simp [hx,hy] at P
    · simp [hy,hz] at Q₁

abbrev Pt := ℝ × ℝ × ℝ
def inner (u v : Pt) := u.1*v.1 + u.2.1*v.2.1 + u.2.2*v.2.2
def volume (u v w : Pt) := u.1*(v.2.1*w.2.2-v.2.2*w.2.1) +
   u.2.1*(v.2.2*w.1-v.1*w.2.2) + u.2.2*(v.1*w.2.1-v.2.1*w.1)
theorem perpendicular_volume (u v w : Pt)
    (a : inner u v = 0) (b : inner v w = 0) (c : inner u w = 0) :
    volume u v w ^ 2 = inner u u * inner v v * inner w w := by
  calc
    _ = inner u u * inner v v * inner w w + 2*inner u v*inner v w*inner u w
       - inner u u * (inner v w)^2 - inner v v * (inner u w)^2
       - inner w w * (inner u v)^2 := by simp only [volume,inner]; ring
    _ = _ := by rw [a,b,c]; ring

theorem volume_ratio (x y q : ℝ)
    (hx : x^2 = q^3) (hy : y^2 = (q/2)^3) (ne : y ≠ 0) :
    (x/(2*y))^2 = 2 := by
  rw [div_pow,div_eq_iff (pow_ne_zero 2 (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) ne))]
  linear_combination hx - 8 * hy

end Turned
