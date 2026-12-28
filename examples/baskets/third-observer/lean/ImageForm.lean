import ClockAlgebra
namespace ImageForm
open Lean.Grind ClockAlgebra
variable {K : Type} [CommRing K]

set_option maxHeartbeats 3800000
set_option maxRecDepth 8192
local notation "V" => Quad K

def perp (p q : V) :=
  mkQ (qb p*qc q-qc p*qb q) (qc p*qa q-qa p*qc q) (qa p*qb q-qb p*qa q)

def inner3 (p q : V) :=
  qa p*qa q + qb p*qb q + qc p*qc q

def volume (p q d : V) :=
  inner3 (perp p q) d

def area (p : V) :=
  qb p*qb p - (qa p+qa p)*(qc p+qc p)

def blend3 (u v w : V) (x y z : K) :=
  mkQ (qa u*x+qa v*y+qa w*z) (qb u*x+qb v*y+qb w*z) (qc u*x+qc v*y+qc w*z)

def pairing (p q : V) :=
  (qb p+qb p)*qb q - qa p*qc q - qc p*qa q

def equation (u v w : V) (x y z : K) :=
  pairing (blend3 u v w x y z) (blend3 u v w x y z)

def traceForm (u v w : V) :=
  mkQ (pairing u u) (pairing u v) (pairing u w)

def fullDet (u v w : V) :=
  volume (traceForm u v w) (mkQ (pairing v u) (pairing v v) (pairing v w)) (mkQ (pairing w u) (pairing w v) (pairing w w))

def partDisc (u v : V) :=
  pairing u v*pairing u v - pairing u u*pairing v v

def slopeGap (p d : V) (s t : K) :=
  qb p*qa d-qa p*qb d+(qc p*qa d-qa p*qc d)*(s+t)+(qc p*qb d-qb p*qc d)*s*t

theorem motion_law (p d : V) (s t : K) :
    val p t*val d s-val p s*val d t =
      (t-s)*slopeGap p d s t := by
  simp only [slopeGap,val,qa,qb,qc]
  grind

theorem image_law (p q d : V) (t : K) :
    equation (perp q d) (perp d p) (perp p q) (val p t) (val q t) (val d t) =
      0 := by
  simp only [equation,pairing,blend3,perp,val,qa,qb,qc,mkQ]
  grind

theorem infinity_law (u v : V) :
    partDisc u v =
      area (perp u v) := by
  simp only [partDisc,pairing,area,perp,qa,qb,qc,mkQ]
  grind

theorem scale_law (p q d : V) :
    area (perp (perp q d) (perp d p)) =
      volume p q d*volume p q d*area d := by
  simp only [area,volume,inner3,perp,qa,qb,qc,mkQ]
  grind

theorem determinant_law (u v w : V) :
    fullDet u v w =
      -(volume u v w*volume u v w+volume u v w*volume u v w) := by
  simp only [fullDet,traceForm,volume,inner3,perp,pairing,qa,qb,qc,mkQ]
  grind

theorem cofactor_law (p q d : V) :
    volume (perp q d) (perp d p) (perp p q) =
      volume p q d*volume p q d := by
  simp only [volume,inner3,perp,qa,qb,qc,mkQ]
  grind

theorem polynomial_law (u v w : V) (x y z : K) :
    equation u v w x y z =
      pairing u u*x*x+(pairing u v+pairing u v)*x*y+pairing v v*y*y+(pairing u w+pairing u w)*x*z+(pairing v w+pairing v w)*y*z+pairing w w*z*z := by
  simp only [equation,pairing,blend3,qa,qb,qc,mkQ]
  grind

theorem scaling_law (u v w : V) (x y z r : K) :
    equation u v w (x*r) (y*r) (z*r) =
      equation u v w x y z*r*r := by
  simp only [equation,pairing,blend3,qa,qb,qc,mkQ]
  grind
end ImageForm
