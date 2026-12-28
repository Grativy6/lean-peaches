From Stdlib Require Import ZArith Reals Lia Lra.
Require Import Guard OneEllipse SevenExactly AllDigits PairLines.
Open Scope R_scope.
Local Abbreviation K := R.



Definition Ordered (m:nat) (r:nat->R) :=
  forall i:nat,(i+1<m)%nat -> r i<r (i+1)%nat.

Definition Forces (m:nat) (q:nat->Report) :=
  forall a b c d e f:R,OneEllipse.Nonzero R 0 a b c d e f ->
    (forall i:nat,(i<m)%nat -> Hits (q i) a b c d e f) ->
    OneEllipse.Proper R 0 Rplus Rmult Rminus Rlt a b c d e f.

Definition Design (m n:nat) :=
  exists r:nat->R, exists q:nat->Report, Ordered m r /\
    (forall i:nat,(i<m)%nat -> Correct n (r i) (q i)) /\ Forces m q.

Theorem ordered_law (r:nat->R) (m:nat) (p:Ordered m r) (i j:nat)
    (h:(i<j)%nat) (g:(j<m)%nat) : r i<r j.
Proof.
  induction j as [|j ih]. lia.
  replace (Datatypes.S j) with (j+1)%nat by lia.
  destruct (Nat.eq_dec i j) as [-> | ne].
  - apply p;lia.
  - apply (Rlt_trans _ (r j));[apply ih|apply p];lia.
Qed.

Definition center (p:Report) : XY R := (2*IZR (fst p),2*IZR (snd p)).

Theorem center_law (p:Report) : Coordinates p (center p).
Proof.
  unfold Coordinates,Guard.inside,Guard.inBand,Guard.unitBox,Guard.iv,Guard.lo,Guard.hi,
    Guard.subI,Guard.addI,Guard.unitI,Guard.x,Guard.y,Guard.zx,Guard.zy,center.
  cbn [fst snd]. repeat first [rewrite plus_IZR|rewrite minus_IZR|rewrite mult_IZR].
  repeat split;lra.
Qed.

Theorem hit_law (l r:Line) (p:Report) (h:quadratic l r p=0%Z) :
    Hits p (IZR (qA l r)) (IZR (qB l r)) (IZR (qC l r))
      (IZR (qD l r)) (IZR (qE l r)) (IZR (qF l r)).
Proof.
  exists (center p). split. apply center_law.
  pose proof (f_equal IZR h) as v. unfold quadratic,PairLines.x,PairLines.y in v.
  repeat first [rewrite plus_IZR in v|rewrite mult_IZR in v].
  unfold OneEllipse.through,Guard.evalQ,Guard.x,Guard.y,center. cbn [fst snd].
  exact v.
Qed.

Theorem bad_law (l r:Line) (live:Live l r) (d:test l r=0%Z) :
    OneEllipse.Nonzero R 0 (IZR (qA l r)) (IZR (qB l r)) (IZR (qC l r))
      (IZR (qD l r)) (IZR (qE l r)) (IZR (qF l r)) /\
    ~ OneEllipse.Proper R 0 Rplus Rmult Rminus Rlt (IZR (qA l r)) (IZR (qB l r)) (IZR (qC l r))
      (IZR (qD l r)) (IZR (qE l r)) (IZR (qF l r)).
Proof.
  split.
  - intros [a [b [c _]]].
    destruct live as [p | [q|s]];apply not_0_IZR in p || apply not_0_IZR in q || apply not_0_IZR in s;contradiction.
  - intro h. apply (proj2 h).
    pose proof (f_equal IZR d) as v. unfold test in v.
    repeat first [rewrite plus_IZR in v|rewrite minus_IZR in v|rewrite mult_IZR in v].
    unfold OneEllipse.full,Guard.detQ,Guard.deltaQ. lra.
Qed.

Theorem four_law (m:nat) (q:nat->Report) (small:(m<=4)%nat) : ~Forces m q.
Proof.
  destruct (PairLines.four_law (q 0%nat) (q 1%nat) (q 2%nat) (q 3%nat))
    as [l [r [v [z [a [b [c d]]]]]]].
  destruct (bad_law l r v z) as [live dead].
  intro h. apply dead. apply (h _ _ _ _ _ _ live).
  intros i u. apply hit_law.
  do 4 (destruct i as [|i]; [assumption|]). lia.
Qed.

Theorem necessary_law (m n:nat) (p:Design m n) : (5<=m)%nat /\ (7<=n)%nat.
Proof.
  destruct p as [r [q [_ [cal f]]]]. split.
  - destruct (Nat.le_gt_cases 5 m);auto. exfalso. apply (four_law m q (ltac:(lia)));exact f.
  - destruct (Nat.le_gt_cases 7 n);auto. exfalso.
    assert (low:(n<=6)%nat) by lia. destruct (counterpart_law n) as [a b].
    exact (b (f _ _ _ _ _ _ a (fun i hi => SevenExactly.rivals_law n low _ _ (cal i hi)))).
Qed.

Definition seed {V:Type} (p q r s t:V) (i:nat) : V :=
  match i with 0%nat=>p | 1%nat=>q | 2%nat=>r | 3%nat=>s | _=>t end.

Theorem seed_law (n:nat) (h:(7<=n)%nat) : Design 5 n.
Proof.
  destruct (proj2 (five_law n) h)
    as [a [b [c [d [e [p [q [r [s [t [g1 [g2 [g3 [g4 [h1 [h2 [h3 [h4 [h5 f]]]]]]]]]]]]]]]]]]].
  exists (seed a b c d e),(seed p q r s t). split.
  - intros i hi. do 4 (destruct i as [|i];[cbn [seed Nat.add];assumption|]). lia.
  - split.
    + intros i hi. do 5 (destruct i as [|i];[cbn [seed];assumption|]). lia.
    + intros a0 b0 c0 d0 e0 g nz ok.
      exact (f _ _ _ _ _ _ nz (ok 0%nat (ltac:(lia))) (ok 1%nat (ltac:(lia)))
        (ok 2%nat (ltac:(lia))) (ok 3%nat (ltac:(lia))) (ok 4%nat (ltac:(lia)))).
Qed.

Definition insertOne {V:Type} (s:nat->V) (v:V) (i:nat) : V :=
  match i with 0%nat=>s 0%nat | 1%nat=>v | Datatypes.S j=>s j end.

Theorem extend_law (m n:nat) (h:Design m n) : Design (m+1)%nat n.
Proof.
  pose proof (proj1 (necessary_law _ _ h)) as enough.
  destruct h as [r [q [ord [correct ok]]]].
  set (mid:=(r 0%nat+r 1%nat)/2).
  pose proof (proj1 (correct 0%nat (ltac:(lia)))) as left.
  pose proof (proj1 (proj2 (correct 1%nat (ltac:(lia))))) as right.
  pose proof (ord 0%nat (ltac:(lia))) as gap. cbn [Nat.add] in gap.
  destruct (sample_law n mid (ltac:(unfold mid;lra)) (ltac:(unfold mid;lra))) as [v good].
  exists (insertOne r mid),(insertOne q v). split.
  - intros i hi. replace (i+1)%nat with (Datatypes.S i) by lia.
    destruct i as [|[|j]].
    + change (r 0%nat<mid). unfold mid;lra.
    + change (mid<r 1%nat). unfold mid;lra.
    + specialize (ord (Datatypes.S j) (ltac:(lia))).
      replace (Datatypes.S j+1)%nat with (Datatypes.S (Datatypes.S j)) in ord by lia. exact ord.
  - split.
    + intros i hi. destruct i as [|[|j]].
      * exact (correct 0%nat (ltac:(lia))).
      * exact good.
      * exact (correct (Datatypes.S j) (ltac:(lia))).
    + intros a b c d e f nz hits. apply (ok _ _ _ _ _ _ nz).
      intros i hi. destruct i as [|j].
      * exact (hits 0%nat (ltac:(lia))).
      * exact (hits (Datatypes.S (Datatypes.S j)) (ltac:(lia))).
Qed.

Theorem exact_law (m n:nat) : Design m n <-> (5<=m)%nat /\ (7<=n)%nat.
Proof.
  split. apply necessary_law.
  intros [a b]. induction m as [|m ih]. lia.
  destruct (Nat.eq_dec (Datatypes.S m) 5).
  - rewrite e. exact (seed_law _ b).
  - replace (Datatypes.S m) with (m+1)%nat by lia. apply extend_law. apply ih;lia.
Qed.

Theorem actual_law (n:nat) (r:K) (q:Report) (ok:Correct n r q) :
    Hits q 290 (-1623) (-245) (SevenExactly.S n*(-198825))
      (SevenExactly.S n*274110) (SevenExactly.S n*SevenExactly.S n*(-131857839)).
Proof.
  destruct ok as [lo [hi [a1 [b1 [c1 d1]]]]].
  set (s:=SevenExactly.S n).
  exists (s*EverySquare.posX r,s*EverySquare.posY r). split.
  - unfold Coordinates,Guard.inside,Guard.inBand,Guard.unitBox,Guard.iv,Guard.lo,Guard.hi,
      Guard.subI,Guard.addI,Guard.unitI,Guard.x,Guard.y,Guard.zx,Guard.zy,s,SevenExactly.S.
    cbn [fst snd]. repeat first [rewrite plus_IZR|rewrite mult_IZR|rewrite minus_IZR].
    exact (conj (conj a1 b1) (conj c1 d1)).
  - pose proof (EverySquare.parent_law r lo hi) as h.
    unfold ArcBox.eval,Strips.original in h.
    cbn [Strips.conic Strips.aa Strips.bb Strips.cc Strips.dd Strips.ee Strips.ff fst snd] in h.
    pose proof (f_equal (fun u:R=>s*s*u) h) as z.
    unfold OneEllipse.through,Guard.evalQ,Guard.x,Guard.y. cbn [fst snd]. fold s. lra.
Qed.

Theorem thirteen_law (n:nat) : Design 13 n <-> (7<=n)%nat.
Proof. rewrite exact_law. lia. Qed.
Theorem seventeen_law (n:nat) : Design 17 n <-> (7<=n)%nat.
Proof. rewrite exact_law. lia. Qed.
