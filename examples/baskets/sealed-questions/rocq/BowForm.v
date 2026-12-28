From Stdlib Require Import Ring.
Require Import ClockAlgebra ImageForm.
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

Definition bow (x y z a : K) :=
  x+y*a-z*a*a.

Definition signed (a b c r s t : K) :=
  (b-a)*t+(c-b)*r-(c-a)*s.

Definition row3 (p q d : V) (t : K) :=
  mkQ (val p t) (val q t) (val d t).

Definition dist (a b c : K) :=
  (b-a)*(c-b)*(c-a).

Theorem bow_law (x y z a b c : K) :
    signed a b c (bow x y z a) (bow x y z b) (bow x y z c) =
      -(z*dist a b c).
Proof. unfold signed,bow,dist. cbn. ring. Qed.

Theorem margin_law (a b c r s t e : K) :
    signed a b c (r+e) (s-e) (t+e) =
      signed a b c r s t+(e+e)*(c-a).
Proof. unfold signed. cbn. ring. Qed.

Theorem van_law (p q d : V) (a b c : K) :
    volume (row3 p q d a) (row3 p q d b) (row3 p q d c) =
      dist a b c*volume p q d.
Proof. unfold row3,ImageForm.volume,ImageForm.perp,ImageForm.inner3,ClockAlgebra.mkQ,ClockAlgebra.val,ClockAlgebra.qa,ClockAlgebra.qb,ClockAlgebra.qc,dist. cbn. ring. Qed.

Theorem project_law (a b c r s t u v w : K) :
    volume (mkQ (a*u) (r*u) u) (mkQ (b*v) (s*v) v) (mkQ (c*w) (t*w) w) =
      signed a b c r s t*u*v*w.
Proof. unfold ImageForm.volume,ImageForm.inner3,ImageForm.perp,ClockAlgebra.mkQ,ClockAlgebra.qa,ClockAlgebra.qb,ClockAlgebra.qc,signed. cbn. ring. Qed.

Theorem rescale_law (a b c r s t k h : K) :
    signed (k*a) (k*b) (k*c) (h*r) (h*s) (h*t) =
      k*h*signed a b c r s t.
Proof. unfold signed. cbn. ring. Qed.
End Scalar.
