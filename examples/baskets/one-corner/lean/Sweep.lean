import Guard
namespace Sweep
open Lean.Grind Std Guard
attribute [local instance] Lean.Grind.Ring.intCast
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

def front (p q r s : XY K) :=
  turn p q r * dy q s

def back (p q r s : XY K) :=
  turn q r s * dy p q

def riseX (p q r s z : XY K) :=
  front p q r s * (dy r s * dy p z) - back p q r s * (dy p r * dy s z)

def riseY (p q r s w z : XY K) :=
  front p q r s * (dx r s * dy p z) - back p q r s * (dx p r * dy s z)
    - front p q r s * turn r s w + back p q r s * turn p r w

def ray (a b c u v : K) :=
  a*u*u+b*u*v+c*v*v

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem increment_law (p q r s w z : XY K) :
    lead p q r s z - lead p q r s w = dx w z * riseX p q r s z - dy w z * riseY p q r s w z := by
  have step (z : XY K) : lead p q r s z =
      front p q r s * turn r s z * dy p z - back p q r s * turn p r z * dy s z := by
    unfold lead firstW secondW front back;grind
  rw [step,step]
  simp only [riseX,riseY,turn,dx,dy]
  grind

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem rotate_law (p q r s t : XY K) : lead p q r s t = lead q r s t p := by
  rw [←minor_law,←minor_law]
  simp only [minor,triple,xy,diff,pair,x,y,dx,dy]
  grind

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem chord_law (p q r s t : XY K) :
    ray (lead p q r s t) (mix p q r s t) (tailQ p q r s t) (dx p t) (dy p t)
      = firstW p q r s t * turn p q t * turn p s t := by
  simp only [ray,lead,mix,along,tailQ,dk,turn,dx,dy]
  grind

theorem opposite_law (a b c u v : K) (ha : a<0) (h : 0 < ray a b c u v) :
    0 < deltaQ a b c := by
  have id : deltaQ a b c * (v*v) = (a*u+a*u+b*v)*(a*u+a*u+b*v) - 4*a*ray a b c u v :=
    by unfold deltaQ ray;grind
  have sq (x : K) : 0≤x*x := by
    by_cases g : x<0
    · have m := OrderedRing.mul_pos_of_neg_of_neg g g;grind
    have m := OrderedRing.mul_le_mul_of_nonneg_right (show 0≤x by grind) (show 0≤x by grind);grind
  have neg := OrderedRing.mul_neg_of_pos_of_neg h (show 4*a<0 by grind)
  have nonneg := sq (a*u+a*u+b*v)
  by_cases g : 0<deltaQ a b c
  · exact g
  have m := OrderedRing.mul_le_mul_of_nonneg_right (show deltaQ a b c≤0 by grind) (sq v)
  grind

def Turns (p q r s t : XY K) :=
    0 < turn p r t ∧ 0 < turn q r s ∧ 0 < turn p q r ∧ 0 < turn r s t ∧
    0 < turn p q t ∧ 0 < turn p q s ∧ 0 < turn p s t ∧ 0 < turn q s t

theorem signs_law (p q r s t : XY K) (h : Turns p q r s t) (m : lead p q r s t < 0) :
    Certified p q r s t := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := h
  have u : 0 < firstW p q r s t := OrderedRing.mul_pos h1 h2
  have v : 0 < secondW p q r s t := OrderedRing.mul_pos h3 h4
  refine ⟨incidence_law _ _ _ _ _,?_,?_,?_⟩
  · rw [minor_law];exact m
  · apply opposite_law _ _ _ (dx p t) (dy p t) m
    rw [chord_law];exact OrderedRing.mul_pos (OrderedRing.mul_pos u h5) h7
  · rw [determinant_law]
    have uv : 0<firstW p q r s t + secondW p q r s t := by grind
    exact OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos
      (OrderedRing.mul_pos (OrderedRing.mul_pos u v) h5) h6) h7) h8) uv

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem switch_law (p q r s t : XY K) : lead p q r s t = -lead p q r t s := by
  rw [←minor_law,←minor_law]
  simp only [minor,triple]
  grind
end Sweep
