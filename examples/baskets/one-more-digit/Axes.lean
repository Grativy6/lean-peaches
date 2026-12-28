import Windows

namespace LastDigit
open Lean.Grind Std Guard Sweep BandCases
attribute [local instance] Lean.Grind.Ring.intCast
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]



omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem evaluate_law (a b c d e : K) (p q : XY K) :
    evalQ a b c d e (diff (shift p) (shift q)) =
    evalQ (a+b+c) (20*b+40*c) (400*c) (d+e) (20*e) (diff p q) := by
  simp only [evalQ,diff,shift,x,y,pair,dx,dy];grind

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem signs_transfer (a b c d e : K) :
    deltaQ (a+b+c) (20*b+40*c) (400*c) = 400 * deltaQ a b c ∧
    detQ (a+b+c) (20*b+40*c) (400*c) (d+e) (20*e) = 400 * detQ a b c d e := by
  unfold deltaQ detQ;constructor <;> grind

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem inject_law (a b c d e : K) :
    400*(a+b+c)-20*(20*b+40*c)+400*c=400*a ∧
    20*(20*b+40*c)-2*(400*c)=400*b ∧
    20*(d+e)-20*e=20*d := by
  grind

end LastDigit
