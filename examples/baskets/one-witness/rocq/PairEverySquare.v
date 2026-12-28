From Stdlib Require Import ZArith Reals Lra Lia.
Require Import PairStrips PairWholeGrid PairArcBox.
Open Scope R_scope.
Local Abbreviation K := R.

Definition numerX (r : K) :=
  1117906717836720 + 938082390840*r + 220085019*r*r.

Definition numerY (r : K) :=
  -114726784278288 + 652213807728*r - 119305347*r*r.

Definition denom (r : K) :=
  1324473818080 - 620267928*r - 988036*r*r.

Definition posX (r : K) :=
  numerX r/denom r.

Definition posY (r : K) :=
  numerY r/denom r.

Definition armX (r : K) :=
  640*1396 + 497*r.

Definition armY (r : K) :=
  149*1396 - 497*r.

Definition armZ (r : K) :=
  395*1396 + 497*r.

Definition armH (r : K) :=
  439*1396 - 497*r.

Definition leftLevel (r : K) :=
  308*armX r - 379*armY r.

Definition rightLevel (r : K) :=
  874*armH r + 1078*armZ r.

Theorem expansion_law (r:K) :
    numerX r = armZ r*leftLevel r + armX r*rightLevel r /\
    numerY r = armH r*leftLevel r - armY r*rightLevel r /\
    denom r = 2*(armX r*armH r+armY r*armZ r).
Proof.
  unfold numerX,numerY,denom,leftLevel,rightLevel,armX,armY,armZ,armH.
  repeat split;ring.
Qed.

Theorem positive_law (r:K) (lo:0<=r) (hi:r<=1) : 0<denom r.
Proof. unfold denom. nra. Qed.

Theorem interior_law (r:K) (lo:0<=r) (hi:r<=1) : InRange (posX r) (posY r).
Proof.
  pose proof (positive_law r lo hi) as h.
  assert (rr:r*r<=r) by nra.
  assert (z:0<=r*r) by nra.
  assert (end0:2*r-1<=r*r) by (pose proof (Rle_0_sqr (r-1));unfold Rsqr in *;nra).
  assert (a:posX r*denom r=numerX r) by (unfold posX;field;lra).
  assert (b:posY r*denom r=numerY r) by (unfold posY;field;lra).
  assert (c:1000000*posY r*denom r=1000000*numerY r) by (rewrite Rmult_assoc,b;reflexivity).
  unfold InRange. repeat split;apply (Rmult_le_reg_r _ _ _ h);first [rewrite a|rewrite c];
    unfold numerX,numerY,denom;lra.
Qed.

Theorem parent_law (r:K) (lo:0<=r) (hi:r<=1) :
    eval original (posX r) (posY r) = 0.
Proof.
  pose proof (positive_law r lo hi).
  unfold eval,original,posX,posY. cbn [conic aa bb cc dd ee ff fst snd].
  set (x:=numerX r). set (y:=numerY r). set (d:=denom r) in *.
  replace ((290*(x/d) + -1623*(y/d) + -198825)*(x/d) + (-245*(y/d) + 274110)*(y/d) + -131857839)
    with (((290*x-1623*y-198825*d)*x+(-245*y+274110*d)*y-131857839*d*d)/(d*d)) by (field;lra).
  assert (k:(290*x-1623*y-198825*d)*x+(-245*y+274110*d)*y-131857839*d*d=0).
  { unfold x,y,d,numerX,numerY,denom. ring. }
  rewrite k. field;lra.
Qed.

Definition Meets (c:Curve) (k i j:Z) := exists u v:K, Interior k i j u v /\ eval c u v=0.

Theorem digit_law (n:nat) (bound:(n<=6)%nat) (i j:Z)
    (r:K) (lo:0<=r) (hi:r<=1)
    (observed:InCell (10^Z.of_nat n)%Z i j (posX r) (posY r)) :
    Meets rival (10^Z.of_nat n)%Z i j.
Proof.
  assert (h:(1<=10^Z.of_nat n)%Z) by (pose proof (Z.pow_pos_nonneg 10 (Z.of_nat n) (ltac:(lia)) (ltac:(lia)));lia).
  exact (mimic_law _ _ _ h (place_law n bound) _ _ (interior_law _ lo hi) (parent_law _ lo hi) observed).
Qed.

Definition AllReports (c:Curve) :=
  forall n:nat, (n<=6)%nat -> forall i j:Z, forall r:K, 0<=r -> r<=1 ->
     InCell (10^Z.of_nat n)%Z i j (posX r) (posY r) -> Meets c (10^Z.of_nat n)%Z i j.

Theorem one_rival_law :
    (0 < disc original)%Z /\ det original <> 0%Z /\ (disc rival < 0)%Z /\ det rival <> 0%Z /\ AllReports rival.
Proof.
  destruct shapes_law as [a [b [c d]]]. exact (conj a (conj c (conj b (conj d digit_law)))).
Qed.

Theorem any_schedule_law {I:Type} (n:I->nat) (x y:I->Z) (r:I->K)
    (times:forall i,0<=r i /\ r i<=1) (cost:forall i,(n i<=6)%nat)
    (obs:forall i, InCell (10^Z.of_nat (n i))%Z (x i) (y i) (posX (r i)) (posY (r i))) :
    exists c:Curve, (disc c < 0)%Z /\ det c <> 0%Z /\
      forall i, Meets c (10^Z.of_nat (n i))%Z (x i) (y i).
Proof.
  destruct shapes_law as [_ [a [_ b]]]. exists rival. split. exact a. split. exact b.
  intro i. exact (digit_law _ (cost i) _ _ _ (proj1 (times i)) (proj2 (times i)) (obs i)).
Qed.
