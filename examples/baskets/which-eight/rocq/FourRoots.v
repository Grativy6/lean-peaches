From Stdlib Require Import Ring.
Require Import ClockAlgebra.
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
Local Abbreviation p3 := (ClockAlgebra.p3 K plus times).
Local Abbreviation p4 := (ClockAlgebra.p4 K plus times).

Definition s1 (r s t u : K) :=
  r+s+t+u.

Definition s2 (r s t u : K) :=
  r*s+r*t+r*u+s*t+s*u+t*u.

Definition s3 (r s t u : K) :=
  r*s*t+r*s*u+r*t*u+s*t*u.

Definition s4 (r s t u : K) :=
  r*s*t*u.

Definition quartet (r s t u x : K) :=
  (x-r)*(x-s)*(x-t)*(x-u).

Definition tailPart (a b c d e r s t u x : K) :=
  p3 (a-e*s4 r s t u) (b+e*s3 r s t u) (c-e*s2 r s t u) (d+e*s1 r s t u) x.

Theorem reduction_law (a b c d e r s t u x : K) :
    p4 a b c d e x = tailPart a b c d e r s t u x + e * quartet r s t u x.
Proof. unfold tailPart,quartet,ClockAlgebra.p4,ClockAlgebra.p3,ClockAlgebra.p2,ClockAlgebra.p1,s1,s2,s3,s4. ring. Qed.

Theorem reverse_law (r s t u x : K) :
    quartet r s t u x = (r-x)*(s-x)*(t-x)*(u-x).
Proof. unfold quartet. ring. Qed.

Theorem bridge_law (p q x y f g : K) :
    (p*f-x*g)*y-(q*f-y*g)*x = f*(p*y-q*x).
Proof. ring. Qed.
End Scalar.
