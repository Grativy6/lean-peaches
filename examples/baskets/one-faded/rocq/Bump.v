From Stdlib Require Import Ring.
Require Import ClockAlgebra ImageForm ThreeKnots.
Section Scalar.
Variable K : Type.
Variables zero one : K.
Variables plus times minus : K -> K -> K.
Variable neg : K -> K.
Variable law : ring_theory zero one plus times minus neg eq.
Add Ring local_ring : law.
Local Infix "+" := plus.
Local Infix "*" := times.
Local Infix "-" := minus.
Local Notation "- a" := (neg a).
Local Abbreviation V := (Quad K).
Local Abbreviation mkQ := (ClockAlgebra.mkQ K).
Local Abbreviation qa := (ClockAlgebra.qa K).
Local Abbreviation qb := (ClockAlgebra.qb K).
Local Abbreviation qc := (ClockAlgebra.qc K).
Local Abbreviation val := (ClockAlgebra.val K plus times).
Local Abbreviation slopeGap := (ImageForm.slopeGap K plus times minus).
Local Abbreviation volume := (ImageForm.volume K plus times minus).

Local Abbreviation step := (ThreeKnots.step K plus times).

Definition shift (p : V) (a b u v : K) :=
  mkQ (qa p-a*u+a*b*v) (qb p+u-(a+b)*v) (qc p+v).

Definition lifted (h : V) (a b z u v : K) :=
  mkQ (qa h*z-a*u+a*b*v) (qb h*z+u-(a+b)*v) (qc h*z+v).

Definition swingTerm (a b u v t : K) :=
  (t-a)*(u+(t-b)*v).

Theorem shift_law (p : V) (a b u v t : K) :
    val (shift p a b u v) t =
      val p t + swingTerm a b u v t.
Proof. unfold ClockAlgebra.val,shift,swingTerm,ClockAlgebra.qa,ClockAlgebra.qb,ClockAlgebra.qc,ClockAlgebra.mkQ. cbn. ring. Qed.

Theorem lift_law (h : V) (a b z u v t : K) :
    val (lifted h a b z u v) t =
      val h t*z+swingTerm a b u v t.
Proof. unfold ClockAlgebra.val,lifted,swingTerm,ClockAlgebra.qa,ClockAlgebra.qb,ClockAlgebra.qc,ClockAlgebra.mkQ. cbn. ring. Qed.

Theorem stride_law (h : V) (a b z u v s t : K) :
    val (lifted h a b z u v) t*val h s-val (lifted h a b z u v) s*val h t =
      (t-s)*((u+v*(s+t-a-b))*val h s-swingTerm a b u v s*step h s t).
Proof. unfold lifted,ClockAlgebra.val,swingTerm,ThreeKnots.step,ClockAlgebra.qa,ClockAlgebra.qb,ClockAlgebra.qc,ClockAlgebra.mkQ. cbn. ring. Qed.

Theorem third_law (h : V) (a b c z u k : K) :
    val (lifted h a b z (val h b*u) (step h b c*u+val h c*k)) c =
      val h c*(z+(c-a)*(u+k*(c-b))).
Proof. unfold lifted,ClockAlgebra.val,ThreeKnots.step,ClockAlgebra.qa,ClockAlgebra.qb,ClockAlgebra.qc,ClockAlgebra.mkQ. cbn. ring. Qed.

Theorem difference_law (a b t r j x y z u : K) :
    swingTerm a b (r*x) (j*y+r*u) t - swingTerm a b r j t*z =
      (t-a)*(r*(x+(t-b)*u-z)+j*(t-b)*(y-z)).
Proof. unfold swingTerm. cbn. ring. Qed.

Theorem fourth_law (b c e r j x u v k : K) :
    r*(x+(e-b)*u-(x+(c-b)*u+(e-c)*v))+j*(e-b)*((x+(c-b)*u)-(x+(c-b)*u+(e-c)*v)) =
      (e-c)*(r*(u-v+(e-b)*k)-(e-b)*(r*k+j*v)).
Proof. ring. Qed.
End Scalar.
