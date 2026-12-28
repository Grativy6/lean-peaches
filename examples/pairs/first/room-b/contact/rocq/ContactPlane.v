From Stdlib Require Import Reals Psatz.
Open Scope R_scope.

Definition iffP (a b : Prop) := a <-> b.
Definition both (a b : Prop) := a /\ b.
Definition negP (a : Prop) := ~a.
Definition Scalar := R.
Record V := vec { x : Scalar; y : Scalar; z : Scalar }.
Definition allVec (f : V -> Prop) := forall v, f v.
Definition equal (a b : Scalar) := a=b.
Definition plus (a b : Scalar) := a+b.
Definition minus (a b : Scalar) := a-b.
Definition square (a : Scalar) := a^2.
Definition twice (a : Scalar) := 2*a.
Definition four (a : Scalar) := 4*a.
Definition r0 : Scalar := 0.
Definition r1 : Scalar := 1.
Definition r2 : Scalar := 2.
Definition r4 : Scalar := 4.
Definition r9 : Scalar := 9.
Definition r13 : Scalar := 13.
Definition r45 : Scalar := 45.
Definition r81 : Scalar := 81.
Definition chosen := vec 2 2 1.
Definition alternative := vec (17/4) (-1/4) 1.

Definition Momentum : V -> V -> Prop :=
fun a b => both (equal (twice (plus (x a) (x b))) r9)
  (both (equal (plus (y a) (y b)) r0) (equal (plus (z a) (z b)) r0))
.

Definition Magnitude : V -> Scalar :=
fun v => plus (plus (square (x v)) (square (y v))) (square (z v))
.

Definition Normal : V -> Scalar :=
fun v => plus (plus (twice (x v)) (twice (y v))) (z v)
.

Definition Energy : V -> V -> Prop :=
fun a b => equal (four (plus (Magnitude a) (Magnitude b))) r81
.

Definition Separate : V -> V -> Prop :=
fun a b => equal (minus (Normal b) (Normal a)) r9
.

Definition Circle : V -> Prop :=
fun b => both (equal (Normal b) r9)
  (equal (plus (plus (square (minus (four (x b)) r13))
                     (square (minus (four (y b)) r4)))
               (square (minus (four (z b)) r2))) r45)
.

Definition Straight : V -> Prop :=
fun b => both (equal (x b) (twice (z b))) (equal (y b) (twice (z b)))
.

Definition Blue : V -> Prop :=
fun b => both (equal (x b) r2) (both (equal (y b) r2) (equal (z b) r1))
.

Definition ChecksLaw : Prop :=
allVec (fun a => allVec (fun b =>
  iffP (both (Momentum a b) (both (Energy a b) (Separate a b)))
       (both (Momentum a b) (Circle b))))
.

Definition StraightLaw : Prop :=
allVec (fun b => iffP (both (Circle b) (Straight b)) (Blue b))
.

Definition DifferentLaw : Prop :=
both (Circle chosen) (both (Circle alternative) (negP (Blue alternative)))
.

Theorem checks_law : ChecksLaw.
Proof.
  intros [a b c] [d e f].
  unfold iffP,both,Momentum,Energy,Separate,Circle,Magnitude,Normal,
    equal,plus,minus,square,twice,four,r0,r2,r4,r9,r13,r45,r81,Scalar.
  cbn [x y z]. split; intros [[h [k l]] [p q]];
    assert (a=9/2-d) by lra; assert (b= -e) by lra; assert (c= -f) by lra;
    subst a; subst b; subst c; repeat split; nra.
Qed.

Theorem straight_law : StraightLaw.
Proof.
  intros [a b c]. unfold iffP,both,Circle,Straight,Blue,Normal,equal,plus,minus,
    square,twice,four,r1,r2,r4,r9,r13,r45,Scalar.
  cbn [x y z]. split.
  - intros [[p q] [u v]]. repeat split; lra.
  - intros [u [v w]]. subst a; subst b; subst c. repeat split; nra.
Qed.

Theorem different_law : DifferentLaw.
Proof.
  unfold DifferentLaw,negP,Circle,Normal,Blue,both,equal,plus,minus,square,twice,four,
    chosen,alternative,r1,r2,r4,r9,r13,r45,Scalar.
  cbn [x y z]. repeat split; nra.
Qed.
