import CommonEdge
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace CommonEdge
noncomputable section
local notation "r" => Real.sqrt 5
local notation "s" => Real.sqrt 2

def realC (x : Coord) : ℝ := x.a + x.b * r + x.c * s
def realQ (x : Q) : ℝ := x.1 + x.2.1 * r + x.2.2.1 * s + x.2.2.2*r*s
abbrev Space := ℝ × ℝ × ℝ
def geom (x : V) : Space := (realC x.1, realC x.2.1, realC x.2.2)
def normSq (x : Space) := x.1^2+x.2.1^2+x.2.2^2
def tip (x : V) : Space := (1/2 : ℝ) • geom x
def vertex (m : Nat) : Space := (1/4 : ℝ) • geom (point m)

theorem addQ (p q : Q) : realQ (add4 p q) = realQ p + realQ q := by
  simp only [realQ,add4,Int.cast_add]; ring

theorem scalar_sq (x : Coord) : realQ (sq x) = (realC x)^2 := by
  simp only [realQ,sq,realC]
  push_cast
  linear_combination - (x.b : ℝ)^2 * (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)) -
    (x.c : ℝ)^2 * (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))

theorem normSq_eq (p : V) : normSq (geom p) = realQ (mag p) := by
  simp only [normSq,geom,mag,addQ,scalar_sq]; ring

theorem addGeom (x y : V) : geom (plus x y) = geom x + geom y := by
  ext <;> simp [geom,plus,Coord.plus,realC] <;> ring

theorem negGeom (x : V) : geom (neg x) = -geom x := by
  ext <;> simp [geom,neg,Coord.neg,realC] <;> ring

theorem vertex_eq (m : Nat) :
    vertex m = tip (selected m) - (1/4 : ℝ) • geom center := by
  simp only [vertex,point,addGeom,negGeom,tip]
  ext <;> simp <;> ring

theorem scaling (a : ℝ) (p : Space) : normSq (a • p) = a^2*normSq p := by
  simp [normSq]; ring

theorem each_arrow (p : V) (h : mag p = (6,0,0,0)) :
    normSq (tip p) = 3/2 := by
  simp only [tip,scaling,normSq_eq,h]; norm_num [realQ]

theorem edge (i j : Nat) (h : d2 (point i) (point j) = (64,0,0,0)) :
    normSq (vertex i - vertex j) = 4 := by
  have e : vertex i - vertex j =
      (1/4 : ℝ) • geom (plus (point i) (neg (point j))) := by
    rw [addGeom,negGeom,vertex,vertex,← sub_eq_add_neg]
    ext <;> simp <;> ring
  unfold d2 at h
  rw [e,scaling,normSq_eq,h]
  norm_num [realQ]

end
end CommonEdge
