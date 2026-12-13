import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Polygonal ribbons for the six orders of 2, 3 and 5

A route labels one of the six orderings of three distinct events.
The comparison path is always 235. The sign convention is the route
forward followed by 235 backward. Reflected coordinates reverse area.
-/
noncomputable section
namespace PrimeRibbon

abbrev Pt := ℝ × ℝ
abbrev Steps := Pt × Pt × Pt

inductive Route where
  | r235 | r253 | r325 | r352 | r523 | r532
deriving DecidableEq, Repr

open Route

def order (x : Steps) : Route → Steps
  | r235 => (x.1,x.2.1,x.2.2)
  | r253 => (x.1,x.2.2,x.2.1)
  | r325 => (x.2.1,x.1,x.2.2)
  | r352 => (x.2.1,x.2.2,x.1)
  | r523 => (x.2.2,x.1,x.2.1)
  | r532 => (x.2.2,x.2.1,x.1)

def endpoint (x : Steps) := x.1 + x.2.1 + x.2.2

theorem same_finish (x : Steps) (r : Route) : endpoint (order x r) = endpoint x := by
  cases r <;> simp only [endpoint,order] <;> abel

def det (p q : Pt) := p.1*q.2 - p.2*q.1

/-- Shoelace sum for the path, with a straight final chord back to zero. -/
def area (x : Steps) :=
  (det x.1 (x.1+x.2.1) + det (x.1+x.2.1) (endpoint x))/2

def discrepancy (x : Steps) (r : Route) := area (order x r) - area x

/-- The three arguments are the signed parallelogram areas for
pairs 23, 35 and 25. Each inversion subtracts the corresponding one. -/
def score (a b c : ℝ) : Route → ℝ
  | r235 => 0
  | r253 => -b
  | r325 => -a
  | r352 => -a-c
  | r523 => -b-c
  | r532 => -a-b-c

theorem area_rule (u v w : Pt) (r : Route) :
    discrepancy (u,v,w) r = score (det u v) (det v w) (det u w) r := by
  cases r <;> simp [discrepancy,area,endpoint,order,det,score] <;> ring

def axis (t : ℝ) : Pt := (Real.cos t, Real.sin t)
def unit (t : ℝ) : Steps := (axis t,axis (2*t),axis (3*t))
def vogel (t : ℝ) : Steps :=
  (axis t,Real.sqrt 2 • axis (2*t),Real.sqrt 3 • axis (3*t))

theorem adjacent (a b : ℝ) : det (axis a) (axis b) = Real.sin (b-a) := by
  rw [Real.sin_sub]; simp [det,axis];ring

theorem unit_area (t : ℝ) (r : Route) :
    discrepancy (unit t) r = score (Real.sin t) (Real.sin t) (Real.sin (2*t)) r := by
  rw [unit,area_rule,adjacent,adjacent,adjacent]
  ring_nf

theorem vogel_area (t : ℝ) (r : Route) :
    discrepancy (vogel t) r =
      score (Real.sqrt 2 * Real.sin t) (Real.sqrt 6 * Real.sin t)
        (Real.sqrt 3 * Real.sin (2*t)) r := by
  have scale (a b : ℝ) (v w : Pt) : det (a • v) (b • w)=a*b*det v w := by
    simp [det];ring
  have one (b : ℝ) (v w : Pt) : det v (b • w) = b*det v w := by
    simpa using scale 1 b v w
  rw [vogel,area_rule,scale,one,one,adjacent,adjacent,adjacent,
    ←Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),show (2:ℝ)*3=6 by norm_num]
  ring_nf

end PrimeRibbon
