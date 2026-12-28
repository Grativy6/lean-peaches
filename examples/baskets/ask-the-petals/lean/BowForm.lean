import ImageForm
namespace BowForm
open Lean.Grind ClockAlgebra ImageForm
variable {K : Type} [CommRing K]

set_option maxHeartbeats 3800000
set_option maxRecDepth 8192
local notation "V" => Quad K

def bow (x y z a : K) :=
  x+y*a-z*a*a

def signed (a b c r s t : K) :=
  (b-a)*t+(c-b)*r-(c-a)*s

def row3 (p q d : V) (t : K) :=
  mkQ (val p t) (val q t) (val d t)

def dist (a b c : K) :=
  (b-a)*(c-b)*(c-a)

theorem bow_law (x y z a b c : K) :
    signed a b c (bow x y z a) (bow x y z b) (bow x y z c) =
      -(z*dist a b c) := by
  simp only [signed,bow,dist]
  grind

theorem margin_law (a b c r s t e : K) :
    signed a b c (r+e) (s-e) (t+e) =
      signed a b c r s t+(e+e)*(c-a) := by
  simp only [signed]
  grind

theorem van_law (p q d : V) (a b c : K) :
    volume (row3 p q d a) (row3 p q d b) (row3 p q d c) =
      dist a b c*volume p q d := by
  simp only [row3,volume,perp,inner3,mkQ,val,qa,qb,qc,dist]
  grind

theorem project_law (a b c r s t u v w : K) :
    volume (mkQ (a*u) (r*u) u) (mkQ (b*v) (s*v) v) (mkQ (c*w) (t*w) w) =
      signed a b c r s t*u*v*w := by
  simp only [volume,inner3,perp,mkQ,qa,qb,qc,signed]
  grind

theorem rescale_law (a b c r s t k h : K) :
    signed (k*a) (k*b) (k*c) (h*r) (h*s) (h*t) =
      k*h*signed a b c r s t := by
  simp only [signed]
  grind
end BowForm
