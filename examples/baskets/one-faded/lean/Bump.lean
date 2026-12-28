import ThreeKnots
namespace Bump
open Lean.Grind ClockAlgebra ImageForm ThreeKnots
variable {K : Type} [CommRing K]

set_option maxHeartbeats 3800000
set_option maxRecDepth 8192
local notation "V" => Quad K

def shift (p : V) (a b u v : K) :=
  mkQ (qa p-a*u+a*b*v) (qb p+u-(a+b)*v) (qc p+v)

def lifted (h : V) (a b z u v : K) :=
  mkQ (qa h*z-a*u+a*b*v) (qb h*z+u-(a+b)*v) (qc h*z+v)

def swingTerm (a b u v t : K) :=
  (t-a)*(u+(t-b)*v)

theorem shift_law (p : V) (a b u v t : K) :
    val (shift p a b u v) t =
      val p t + swingTerm a b u v t := by
  simp only [val,shift,swingTerm,qa,qb,qc,mkQ]
  grind

theorem lift_law (h : V) (a b z u v t : K) :
    val (lifted h a b z u v) t =
      val h t*z+swingTerm a b u v t := by
  simp only [val,lifted,swingTerm,qa,qb,qc,mkQ]
  grind

theorem stride_law (h : V) (a b z u v s t : K) :
    val (lifted h a b z u v) t*val h s-val (lifted h a b z u v) s*val h t =
      (t-s)*((u+v*(s+t-a-b))*val h s-swingTerm a b u v s*step h s t) := by
  simp only [lifted,val,swingTerm,step,qa,qb,qc,mkQ]
  grind

theorem third_law (h : V) (a b c z u k : K) :
    val (lifted h a b z (val h b*u) (step h b c*u+val h c*k)) c =
      val h c*(z+(c-a)*(u+k*(c-b))) := by
  simp only [lifted,val,step,qa,qb,qc,mkQ]
  grind

theorem difference_law (a b t r j x y z u : K) :
    swingTerm a b (r*x) (j*y+r*u) t - swingTerm a b r j t*z =
      (t-a)*(r*(x+(t-b)*u-z)+j*(t-b)*(y-z)) := by
  simp only [swingTerm]
  grind

theorem fourth_law (b c e r j x u v k : K) :
    r*(x+(e-b)*u-(x+(c-b)*u+(e-c)*v))+j*(e-b)*((x+(c-b)*u)-(x+(c-b)*u+(e-c)*v)) =
      (e-c)*(r*(u-v+(e-b)*k)-(e-b)*(r*k+j*v)) := by
  grind
end Bump
