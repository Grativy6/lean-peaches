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
Local Abbreviation V := (Quad K).
Local Abbreviation mkQ := (ClockAlgebra.mkQ K).
Local Abbreviation qa := (ClockAlgebra.qa K).
Local Abbreviation qb := (ClockAlgebra.qb K).
Local Abbreviation qc := (ClockAlgebra.qc K).
Local Abbreviation val := (ClockAlgebra.val K plus times).

Definition perp (p q : V) :=
  mkQ (qb p*qc q-qc p*qb q) (qc p*qa q-qa p*qc q) (qa p*qb q-qb p*qa q).

Definition inner3 (p q : V) :=
  qa p*qa q + qb p*qb q + qc p*qc q.

Definition volume (p q d : V) :=
  inner3 (perp p q) d.

Definition area (p : V) :=
  qb p*qb p - (qa p+qa p)*(qc p+qc p).

Definition blend3 (u v w : V) (x y z : K) :=
  mkQ (qa u*x+qa v*y+qa w*z) (qb u*x+qb v*y+qb w*z) (qc u*x+qc v*y+qc w*z).

Definition pairing (p q : V) :=
  (qb p+qb p)*qb q - qa p*qc q - qc p*qa q.

Definition equation (u v w : V) (x y z : K) :=
  pairing (blend3 u v w x y z) (blend3 u v w x y z).

Definition traceForm (u v w : V) :=
  mkQ (pairing u u) (pairing u v) (pairing u w).

Definition fullDet (u v w : V) :=
  volume (traceForm u v w) (mkQ (pairing v u) (pairing v v) (pairing v w)) (mkQ (pairing w u) (pairing w v) (pairing w w)).

Definition partDisc (u v : V) :=
  pairing u v*pairing u v - pairing u u*pairing v v.

Definition slopeGap (p d : V) (s t : K) :=
  qb p*qa d-qa p*qb d+(qc p*qa d-qa p*qc d)*(s+t)+(qc p*qb d-qb p*qc d)*s*t.

Theorem motion_law (p d : V) (s t : K) :
    val p t*val d s-val p s*val d t =
      (t-s)*slopeGap p d s t.
Proof. unfold slopeGap,ClockAlgebra.val,ClockAlgebra.qa,ClockAlgebra.qb,ClockAlgebra.qc,ClockAlgebra.mkQ. cbn. ring. Qed.

Theorem image_law (p q d : V) (t : K) :
    equation (perp q d) (perp d p) (perp p q) (val p t) (val q t) (val d t) =
      zero.
Proof. unfold equation,pairing,blend3,perp,ClockAlgebra.val,ClockAlgebra.qa,ClockAlgebra.qb,ClockAlgebra.qc,ClockAlgebra.mkQ. cbn. ring. Qed.

Theorem infinity_law (u v : V) :
    partDisc u v =
      area (perp u v).
Proof. unfold partDisc,pairing,area,perp,ClockAlgebra.qa,ClockAlgebra.qb,ClockAlgebra.qc,ClockAlgebra.mkQ. cbn. ring. Qed.

Theorem scale_law (p q d : V) :
    area (perp (perp q d) (perp d p)) =
      volume p q d*volume p q d*area d.
Proof. unfold area,volume,inner3,perp,ClockAlgebra.qa,ClockAlgebra.qb,ClockAlgebra.qc,ClockAlgebra.mkQ. cbn. ring. Qed.

Theorem determinant_law (u v w : V) :
    fullDet u v w =
      -(volume u v w*volume u v w+volume u v w*volume u v w).
Proof. unfold fullDet,traceForm,volume,inner3,perp,pairing,ClockAlgebra.qa,ClockAlgebra.qb,ClockAlgebra.qc,ClockAlgebra.mkQ. cbn. ring. Qed.

Theorem cofactor_law (p q d : V) :
    volume (perp q d) (perp d p) (perp p q) =
      volume p q d*volume p q d.
Proof. unfold volume,inner3,perp,ClockAlgebra.qa,ClockAlgebra.qb,ClockAlgebra.qc,ClockAlgebra.mkQ. cbn. ring. Qed.

Theorem polynomial_law (u v w : V) (x y z : K) :
    equation u v w x y z =
      pairing u u*x*x+(pairing u v+pairing u v)*x*y+pairing v v*y*y+(pairing u w+pairing u w)*x*z+(pairing v w+pairing v w)*y*z+pairing w w*z*z.
Proof. unfold equation,pairing,blend3,ClockAlgebra.qa,ClockAlgebra.qb,ClockAlgebra.qc,ClockAlgebra.mkQ. cbn. ring. Qed.

Theorem scaling_law (u v w : V) (x y z r : K) :
    equation u v w (x*r) (y*r) (z*r) =
      equation u v w x y z*r*r.
Proof. unfold equation,pairing,blend3,ClockAlgebra.qa,ClockAlgebra.qb,ClockAlgebra.qc,ClockAlgebra.mkQ. cbn. ring. Qed.
End Scalar.
