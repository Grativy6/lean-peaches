From Stdlib Require Import ZArith Reals Lia Lra.
Require Import PairStrips PairWholeGrid PairArcBox PairEverySquare.
Open Scope R_scope.
Local Abbreviation K := R.

Definition Coarse (x y:K) := InCell 100000%Z 84469454%Z (-8635214)%Z x y.
Definition Fine (x y:K) := InCell 1000000%Z 844694545%Z (-86352135)%Z x y.
Definition Twin (t:K) := Coarse (posX t) (posY t) /\ Fine (posX t) (posY t).
Definition now : K := 59419113615 / 100000000000.
Definition edgeX : K := 1689389090 / 2000000.
Definition edgeY : K := -172704271 / 2000000.

Theorem exact_prints : 0<now /\ now<1 /\ Twin now.
Proof. unfold Twin,Coarse,Fine,InCell,now,posX,posY,numerX,numerY,denom. repeat split;lra. Qed.

Theorem signed_law : 0 < eval original edgeX edgeY /\ eval rival edgeX edgeY < 0.
Proof. unfold eval,original,rival,edgeX,edgeY. cbn [conic aa bb cc dd ee ff fst snd]. split;lra. Qed.

Theorem exclusion_law (x y:K) (h:Coarse x y) (g:Fine x y) :
    eval rival x y < 0.
Proof.
  unfold Coarse,Fine,InCell in *.
  assert (xx:x<=edgeX) by (unfold edgeX;lra).
  assert (yy:edgeY<=y) by (unfold edgeY;lra).
  assert (u:0 <= (edgeX-x)*(IZR (aa rival)*(x+edgeX) + IZR (bb rival)*edgeY + IZR (dd rival))).
  { apply Rmult_le_pos. lra. unfold rival,edgeX,edgeY. cbn [conic aa bb dd fst snd]. lra. }
  assert (v:0 <= (y-edgeY)*(-(IZR (cc rival)*(edgeY+y) + IZR (bb rival)*x + IZR (ee rival)))).
  { apply Rmult_le_pos. lra. unfold rival,edgeY. cbn [conic cc bb ee fst snd]. lra. }
  pose proof (proj2 signed_law) as neg. unfold eval in neg |- *. lra.
Qed.

Theorem two_visits_law :
  Meets rival 100000%Z 84469454%Z (-8635214)%Z /\
  Meets rival 1000000%Z 844694545%Z (-86352135)%Z /\
  ~ exists x y, Coarse x y /\ Fine x y /\ eval rival x y=0.
Proof.
  destruct exact_prints as [a [b [h g]]].
  split. exact (digit_law 5%nat (ltac:(lia)) 84469454%Z (-8635214)%Z now (ltac:(lra)) (ltac:(lra)) h).
  split. exact (digit_law 6%nat (ltac:(lia)) 844694545%Z (-86352135)%Z now (ltac:(lra)) (ltac:(lra)) g).
  intros [x [y [c [d e]]]]. pose proof (exclusion_law x y c d). lra.
Qed.

Theorem time_band (t:K) (lo:0<=t) (hi:t<=1) (h:Twin t):
  59419113614 < 100000000000*t /\ 100000000000*t < 59419113616.
Proof.
  pose proof (positive_law t lo hi) as d.
  unfold Twin,Coarse,Fine,InCell,posX,posY in h.
  destruct h as [[_ [m _]] [_ [_ [n _]]]].
  apply (Rmult_le_compat_r (denom t) _ _ (Rlt_le _ _ d)) in m,n.
  replace (2*IZR 100000 * (numerX t / denom t)*denom t) with (2*IZR 100000*numerX t) in m by (field;lra).
  replace (2*IZR 1000000 * (numerY t / denom t)*denom t) with (2*IZR 1000000*numerY t) in n by (field;lra).
  unfold numerX,numerY,denom in m,n.
  split.
  - pose proof (Rle_0_sqr (100000000000*t-59419113614)). unfold Rsqr in H. lra.
  - pose proof (Rle_0_sqr (100000000000*t-59419113616)). unfold Rsqr in H. lra.
Qed.

Theorem tick_law (j:Z) (lo:(0<=j)%Z) (hi:(j<=100000000000)%Z):
  Twin (IZR j / 100000000000) <-> j=59419113615%Z.
Proof.
  split.
  - intro h. apply IZR_le in lo,hi.
    destruct (time_band (IZR j / 100000000000) (ltac:(lra)) (ltac:(lra)) h) as [p q].
    assert (59419113614 < j)%Z by (apply lt_IZR;lra).
    assert (j < 59419113616)%Z by (apply lt_IZR;lra). lia.
  - intro h. subst. exact (proj2 (proj2 exact_prints)).
Qed.

Theorem earlier_ticks (j:Z) (lo:(0<=j)%Z) (hi:(j<=10000000000)%Z):
   ~Twin (IZR j / 10000000000).
Proof.
  intro h. replace (IZR j / 10000000000) with (IZR (10*j) / 100000000000) in h by (rewrite mult_IZR;field).
  apply (proj1 (tick_law (10*j) (ltac:(lia)) (ltac:(lia)))) in h. lia.
Qed.
