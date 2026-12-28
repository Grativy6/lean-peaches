import ImageForm
namespace ThreeKnots
open Lean.Grind ClockAlgebra ImageForm
variable {K : Type} [CommRing K]

set_option maxHeartbeats 3800000
set_option maxRecDepth 8192
local notation "V" => Quad K

def step (d : V) (a c : K) :=
  qb d + qc d*(a+c)

def turn (p d : V) (b : K) :=
  qc p*qa d-qa p*qc d+(qc p*qb d-qb p*qc d)*b

def curve (f u k a b : K) :=
  mkQ (f-u*a+k*a*b) (u-k*(a+b)) k

def line (q d : V) (x y : K) :=
  mkQ (x*qa q+y*qa d) (x*qb q+y*qb d) (x*qc q+y*qc d)

theorem difference_law (d : V) (a c : K) :
    val d c-val d a =
      (c-a)*step d a c := by
  simp only [val,step,qa,qb,qc]
  grind

theorem change_law (p d : V) (a b c : K) :
    slopeGap p d b c-slopeGap p d a b =
      (c-a)*turn p d b := by
  simp only [slopeGap,turn,qa,qb,qc]
  grind

theorem position_law (f u k a b t : K) :
    val (curve f u k a b) t =
      f+(t-a)*(u+k*(t-b)) := by
  simp only [val,curve,mkQ,qa,qb,qc]
  grind

theorem speed_law (f u k a b s t : K) :
    val (curve f u k a b) t-val (curve f u k a b) s =
      (t-s)*(u+k*(s+t-a-b)) := by
  simp only [val,curve,mkQ,qa,qb,qc]
  grind

theorem affine_law (q d : V) (x y t : K) :
    val (line q d x y) t =
      x*val q t+y*val d t := by
  simp only [line,val,mkQ,qa,qb,qc]
  grind

theorem along_law (q d : V) (x y s t : K) :
    val (line q d x y) t*val d s-val (line q d x y) s*val d t =
      x*(val q t*val d s-val q s*val d t) := by
  simp only [line,val,mkQ,qa,qb,qc]
  grind

theorem row_law (q d : V) (x y : K) :
    volume (line q d x y) q d =
      0 := by
  simp only [volume,inner3,perp,line,mkQ,qa,qb,qc]
  grind

theorem column_law (q d : V) (x y : K) :
    volume q (line q d x y) d =
      0 := by
  simp only [volume,inner3,perp,line,mkQ,qa,qb,qc]
  grind
end ThreeKnots
