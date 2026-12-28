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

Definition step (d : V) (a c : K) :=
  qb d + qc d*(a+c).

Definition turn (p d : V) (b : K) :=
  qc p*qa d-qa p*qc d+(qc p*qb d-qb p*qc d)*b.

Definition curve (f u k a b : K) :=
  mkQ (f-u*a+k*a*b) (u-k*(a+b)) k.

Definition line (q d : V) (x y : K) :=
  mkQ (x*qa q+y*qa d) (x*qb q+y*qb d) (x*qc q+y*qc d).

Theorem difference_law (d : V) (a c : K) :
    val d c-val d a =
      (c-a)*step d a c.
Proof. unfold ClockAlgebra.val,step,ClockAlgebra.qa,ClockAlgebra.qb,ClockAlgebra.qc. cbn. ring. Qed.

Theorem change_law (p d : V) (a b c : K) :
    slopeGap p d b c-slopeGap p d a b =
      (c-a)*turn p d b.
Proof. unfold ImageForm.slopeGap,turn,ClockAlgebra.qa,ClockAlgebra.qb,ClockAlgebra.qc. cbn. ring. Qed.

Theorem position_law (f u k a b t : K) :
    val (curve f u k a b) t =
      f+(t-a)*(u+k*(t-b)).
Proof. unfold ClockAlgebra.val,curve,ClockAlgebra.mkQ,ClockAlgebra.qa,ClockAlgebra.qb,ClockAlgebra.qc. cbn. ring. Qed.

Theorem speed_law (f u k a b s t : K) :
    val (curve f u k a b) t-val (curve f u k a b) s =
      (t-s)*(u+k*(s+t-a-b)).
Proof. unfold ClockAlgebra.val,curve,ClockAlgebra.mkQ,ClockAlgebra.qa,ClockAlgebra.qb,ClockAlgebra.qc. cbn. ring. Qed.

Theorem affine_law (q d : V) (x y t : K) :
    val (line q d x y) t =
      x*val q t+y*val d t.
Proof. unfold line,ClockAlgebra.val,ClockAlgebra.mkQ,ClockAlgebra.qa,ClockAlgebra.qb,ClockAlgebra.qc. cbn. ring. Qed.

Theorem along_law (q d : V) (x y s t : K) :
    val (line q d x y) t*val d s-val (line q d x y) s*val d t =
      x*(val q t*val d s-val q s*val d t).
Proof. unfold line,ClockAlgebra.val,ClockAlgebra.mkQ,ClockAlgebra.qa,ClockAlgebra.qb,ClockAlgebra.qc. cbn. ring. Qed.

Theorem row_law (q d : V) (x y : K) :
    volume (line q d x y) q d =
      zero.
Proof. unfold ImageForm.volume,ImageForm.inner3,ImageForm.perp,line,ClockAlgebra.mkQ,ClockAlgebra.qa,ClockAlgebra.qb,ClockAlgebra.qc. cbn. ring. Qed.

Theorem column_law (q d : V) (x y : K) :
    volume q (line q d x y) d =
      zero.
Proof. unfold ImageForm.volume,ImageForm.inner3,ImageForm.perp,line,ClockAlgebra.mkQ,ClockAlgebra.qa,ClockAlgebra.qb,ClockAlgebra.qc. cbn. ring. Qed.
End Scalar.
