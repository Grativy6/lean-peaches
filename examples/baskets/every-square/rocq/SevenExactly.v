From Stdlib Require Import ZArith Reals Lra Lia.
Require Import Guard Reports BandCases DialSets OneCorner OneEllipse.
Require Import Strips WholeGrid ArcBox EverySquare.
Open Scope R_scope.


Definition Report := (Z*Z)%type.
Definition scale (n:nat) := (10^Z.of_nat n)%Z.
Definition Correct (n:nat) (r:R) (f:Report) :=
  0<=r /\ r<=1 /\ InCell (scale n) (fst f) (snd f) (posX r) (posY r).

Definition Coordinates (f:Report) (p:XY R) :=
  Guard.inside R Rle IZR ((2*fst f)%Z,(2*snd f)%Z) p.

Definition Hits (f:Report) (a b c d e g:R) :=
  exists z:XY R, Coordinates f z /\ OneEllipse.through R Rplus Rmult a b c d e g z=0.

Definition OnlyHyperbolas (p q r s t:Report) :=
  forall a b c d e g:R, OneEllipse.Nonzero R 0 a b c d e g ->
    Hits p a b c d e g -> Hits q a b c d e g -> Hits r a b c d e g ->
    Hits s a b c d e g -> Hits t a b c d e g -> OneEllipse.Proper R 0 Rplus Rmult Rminus Rlt a b c d e g.

Definition EachChoice (p q r s t:Report) :=
  forall a b c d e:XY R, Coordinates p a -> Coordinates q b -> Coordinates r c ->
    Coordinates s d -> Coordinates t e -> Guard.Certified R 0 Rplus Rmult Rminus Rlt a b c d e.

Definition Possible (n:nat) :=
  exists u v w x y:R,exists p q r s t:Report,
    u<v /\ v<w /\ w<x /\ x<y /\
    Correct n u p /\ Correct n v q /\ Correct n w r /\ Correct n x s /\ Correct n y t /\
    OnlyHyperbolas p q r s t.

Definition A := IZR (aa rival).
Definition B := IZR (bb rival).
Definition C := IZR (cc rival).
Definition S (n:nat) : R := 2*IZR (scale n).
Definition D (n:nat) := S n*IZR (dd rival).
Definition E (n:nat) := S n*IZR (ee rival).
Definition F (n:nat) := S n*S n*IZR (ff rival).

Theorem counterpart_law (n:nat) :
    OneEllipse.Nonzero R 0 A B C (D n) (E n) (F n) /\
    ~OneEllipse.Proper R 0 Rplus Rmult Rminus Rlt A B C (D n) (E n) (F n).
Proof.
  assert (ha:A<>0) by (unfold A;apply not_0_IZR;discriminate).
  assert (hd:Guard.deltaQ R Rplus Rmult Rminus A B C < 0).
  { assert (e:IZR (disc rival)=Guard.deltaQ R Rplus Rmult Rminus A B C).
    { unfold disc,Guard.deltaQ,A,B,C. rewrite minus_IZR,!mult_IZR. ring. }
    rewrite <-e. apply IZR_lt. exact (proj1 (proj2 shapes_law)). }
  split. intros [bad _]. contradiction. intros [bad _]. lra.
Qed.

Theorem scale_law (n:nat) (u v:R) :
    OneEllipse.through R Rplus Rmult A B C (D n) (E n) (F n) (S n*u,S n*v) =
    S n*S n*ArcBox.eval rival u v.
Proof.
  unfold OneEllipse.through,Guard.evalQ,Guard.x,Guard.y,A,B,C,D,E,F,ArcBox.eval.
  cbn [fst snd]. ring.
Qed.

Theorem rivals_law (n:nat) (lo:(n<=6)%nat) (r:R) (q:Report) (ok:Correct n r q) :
    Hits q A B C (D n) (E n) (F n).
Proof.
  destruct ok as [p [hk w]].
  destruct (digit_law n lo (fst q) (snd q) r p hk w) as [x [y [[xl [xh [yl yh]]] eq0]]].
  exists (S n*x,S n*y). split.
  - unfold Coordinates,Guard.inside,Guard.inBand,Guard.unitBox,Guard.subI,Guard.addI,Guard.unitI,
      Guard.lo,Guard.hi,Guard.iv,Guard.zx,Guard.zy,Guard.x,Guard.y,S,scale.
    cbn [fst snd]. repeat first [rewrite plus_IZR|rewrite minus_IZR|rewrite mult_IZR].
    repeat split;lra.
  - rewrite scale_law,eq0. ring.
Qed.

Theorem lower_law (n:nat) (lo:(n<=6)%nat) : ~ Possible n.
Proof.
  intros [u [v [w [x [y [p [q [r [s [t [_ [_ [_ [_ [a1 [a2 [a3 [a4 [a5 h]]]]]]]]]]]]]]]]]]].
  destruct (counterpart_law n) as [z no].
  exact (no (h _ _ _ _ _ _ z (rivals_law n lo _ _ a1) (rivals_law n lo _ _ a2)
    (rivals_law n lo _ _ a3) (rivals_law n lo _ _ a4) (rivals_law n lo _ _ a5))).
Qed.

Theorem each_law : EachChoice (coarse s70) (coarse s71) (coarse s72) (coarse s73) (coarse s74).
Proof. intros a b c d e h1 h2 h3 h4 h5. exact (BandCases.box_law (proj1 seven_corner) h1 h2 h3 h4 h5). Qed.

Theorem positive_law : OnlyHyperbolas (coarse s70) (coarse s71) (coarse s72) (coarse s73) (coarse s74).
Proof.
  intros a b c d e g nz [p [p0 p1]] [q [q0 q1]] [r [r0 r1]] [s [s0 s1]] [t [t0 t1]].
  pose proof (BandCases.box_law (proj1 seven_corner) p0 q0 r0 s0 t0) as cert.
  refine (OneEllipse.anchor_law R 0 1 Rplus Rmult Rminus Ropp RTheory Rlt
      Rmult_lt_0_compat _ Rmult_integral_contrapositive_currified _ _ _ p q r s t a b c d e g cert nz p1 q1 r1 s1 t1).
  all:intros;nra.
Qed.

Definition atTick (s:Stamp) : R := IZR (moment s)/IZR step.

Theorem calibrated_law :
    Correct 7 (atTick s70) (coarse s70) /\ Correct 7 (atTick s71) (coarse s71) /\
    Correct 7 (atTick s72) (coarse s72) /\ Correct 7 (atTick s73) (coarse s73) /\
    Correct 7 (atTick s74) (coarse s74).
Proof.
  unfold Correct,InCell,atTick,s70,s71,s72,s73,s74,moment,step,mark,coarse,posX,posY,numerX,numerY,denom.
  replace (scale 7) with 10000000%Z by reflexivity.
  cbn [fst snd]. repeat split;lra.
Qed.

Theorem upper_law : Possible 7.
Proof.
  exists (atTick s70),(atTick s71),(atTick s72),(atTick s73),(atTick s74),
    (coarse s70),(coarse s71),(coarse s72),(coarse s73),(coarse s74).
  destruct calibrated_law as [a [b [c [d e]]]].
  do 4 (split;[unfold atTick,s70,s71,s72,s73,s74,moment,step,mark;
    cbn [fst snd];lra|]).
  exact (conj a (conj b (conj c (conj d (conj e positive_law))))).
Qed.

Theorem minimum_law : Possible 7 /\
    EachChoice (coarse s70) (coarse s71) (coarse s72) (coarse s73) (coarse s74) /\
    forall n:nat, Possible n -> (7<=n)%nat.
Proof.
  split. exact upper_law. split. exact each_law. intros n h. destruct (Nat.lt_ge_cases n 7) as [lo|ok];[|exact ok].
  exfalso. exact (lower_law n (ltac:(lia)) h).
Qed.
