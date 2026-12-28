import ClockAlgebra
namespace FourRoots
open Lean.Grind ClockAlgebra
variable {K : Type} [CommRing K]

def s1 (r s t u : K) :=
  r+s+t+u

def s2 (r s t u : K) :=
  r*s+r*t+r*u+s*t+s*u+t*u

def s3 (r s t u : K) :=
  r*s*t+r*s*u+r*t*u+s*t*u

def s4 (r s t u : K) :=
  r*s*t*u

def quartet (r s t u x : K) :=
  (x-r)*(x-s)*(x-t)*(x-u)

def tailPart (a b c d e r s t u x : K) :=
  p3 (a-e*s4 r s t u) (b+e*s3 r s t u) (c-e*s2 r s t u) (d+e*s1 r s t u) x

theorem reduction_law (a b c d e r s t u x : K) :
    p4 a b c d e x = tailPart a b c d e r s t u x + e * quartet r s t u x := by
  unfold tailPart quartet p4 p3 p2 p1 s1 s2 s3 s4
  grind

theorem reverse_law (r s t u x : K) :
    quartet r s t u x = (r-x)*(s-x)*(t-x)*(u-x) := by
  unfold quartet
  grind

theorem bridge_law (p q x y f g : K) :
    (p*f-x*g)*y-(q*f-y*g)*x = f*(p*y-q*x) := by
  grind
end FourRoots
