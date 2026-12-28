From Stdlib Require Import ZArith Reals Lra Lia.
Require Import Lattice FineGrid CommonCell.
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

Definition Compares (x u:K) :=
  forall n:nat, (n<=6)%nat -> forall i:Z,
  (2*10^n*x<=IZR i <-> 2*10^n*u<=IZR i) /\ (IZR i<=2*10^n*x <-> IZR i<=2*10^n*u).

Definition Read (n:nat) (i:Z) (x:K) := 2*IZR i-1 <= 2*10^n*x /\ 2*10^n*x <= 2*IZR i+1.

Definition SameReadings (x u:K) := forall n:nat, (n<=6)%nat -> forall i:Z, Read n i x <-> Read n i u.

Theorem threshold_law (n:nat) (bound:(n<=6)%nat) (i:Z) :
    2*10^n * wall (i*10^Z.of_nat (6-n))%Z = IZR i.
Proof.
  unfold wall. rewrite mult_IZR.
  rewrite <-pow_IZR. change (IZR 10) with 10.
  replace (2*10^n*(IZR i*10^(6-n)/2000000)) with ((10^n*10^(6-n))*IZR i/1000000) by field.
  rewrite <-pow_add. replace (n+(6-n))%nat with 6%nat by lia. field.
Qed.

Theorem compares_law (x u:K) (same:Same x u) : Compares x u.
Proof.
  intros n bound i.
  assert (h:0<2*10^n) by (apply Rmult_lt_0_compat;[lra|apply pow_lt;lra]).
  pose proof (threshold_law n bound i) as e.
  set (y:=wall (i*10^Z.of_nat (6-n))%Z) in *.
  destruct (same (i*10^Z.of_nat (6-n))%Z) as [a b]. fold y in a,b.
  rewrite <-e. split;split;intro hx.
  - apply Rmult_le_compat_l;[lra|]. apply a. exact (Rmult_le_reg_l _ _ _ h hx).
  - apply Rmult_le_compat_l;[lra|]. apply a. exact (Rmult_le_reg_l _ _ _ h hx).
  - apply Rmult_le_compat_l;[lra|]. apply b. exact (Rmult_le_reg_l _ _ _ h hx).
  - apply Rmult_le_compat_l;[lra|]. apply b. exact (Rmult_le_reg_l _ _ _ h hx).
Qed.

Theorem reading_law (x u:K) (same:Compares x u) : SameReadings x u.
Proof.
  intros n bound i.
  pose proof (proj2 (same n bound (2*i-1)%Z)) as a.
  pose proof (proj1 (same n bound (2*i+1)%Z)) as b.
  rewrite minus_IZR,mult_IZR in a. rewrite plus_IZR,mult_IZR in b.
  unfold Read. rewrite a,b. reflexivity.
Qed.

Theorem shared_law (r:K) (lo:0<=r) (hi:r<=1) :
    exists u v:K, eval rival u v=0 /\
        Same (posX r) u /\ Same (posY r) v /\ Compares (posX r) u /\ Compares (posY r) v.
Proof.
  destruct (mimic_law _ _ (interior_law r lo hi) (parent_law r lo hi)) as [u [v [p [x y]]]].
  exists u,v. exact (conj p (conj x (conj y (conj (compares_law _ _ x) (compares_law _ _ y))))).
Qed.

Theorem combined_law (r:K) (lo:0<=r) (hi:r<=1) :
    exists u v:K, eval rival u v=0 /\
      forall m n:nat, (m<=6)%nat -> (n<=6)%nat -> forall i j:Z,
        (Read m i (posX r) /\ Read n j (posY r)) <-> (Read m i u /\ Read n j v).
Proof.
  destruct (shared_law r lo hi) as [u [v [p [_ [_ [x y]]]]]].
  exists u,v. split. exact p.
  intros m n a b i j. rewrite (reading_law _ _ x m a i),(reading_law _ _ y n b j). reflexivity.
Qed.

Theorem single_ellipse_law :
    (0<disc original)%Z /\ det original <> 0%Z /\ (disc rival<0)%Z /\ det rival<>0%Z /\
    forall r:K, 0<=r -> r<=1 -> exists u v:K, eval rival u v=0 /\
        SameReadings (posX r) u /\ SameReadings (posY r) v.
Proof.
  destruct shapes_law as [a [b [c d]]]. split;[exact a|]. split;[exact c|]. split;[exact b|]. split;[exact d|].
  intros r lo hi. destruct (shared_law r lo hi) as [u [v [p [_ [_ [x y]]]]]].
  exists u,v. exact (conj p (conj (reading_law _ _ x) (reading_law _ _ y))).
Qed.
