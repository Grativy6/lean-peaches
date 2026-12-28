(* Explicit bound on consecutive realizable exponents at a fixed stride. *)
From Stdlib Require Import List Arith ZArith Lia.
Require Import PairCut PolynomialRows.
Require RowScale.
Import ListNotations.
Open Scope nat_scope.

Definition realized k b := exists n,k<n /\ RowScale.ways n k=2^b.
Definition terms b k t i := b+t*k*i.

Lemma one n : RowScale.ways n 1=1+n.
Proof.
  change (1+RowScale.F.bin n 1=1+n). now rewrite RowScale.one_count.
Qed.
Lemma decide_real k b : 1<=k -> realized k b \/ ~realized k b.
Proof.
  intro K.
  destruct (in_dec Nat.eq_dec (2^b)
    (map (fun n=>RowScale.ways n k) (seq (S k) (2^b)))) as [Y|N].
  - left. apply in_map_iff in Y. destruct Y as [x [X D]]. rewrite in_seq in D. exists x;split;[lia|assumption].
  - right. intros [n [U V]]. apply N. apply in_map_iff. exists n. split;auto.
    pose proof (RowScale.larger n 1 k K) as L. rewrite one in L. apply in_seq;lia.
Qed.

Open Scope Z_scope.
Definition qualifies k q x := Z.of_nat k<=x /\ exists y, Z.of_nat k<=y /\
          poly k y = q^Z.of_nat k * poly k x.
Lemma scaled k t b n m : (k<n)%nat -> (k<m)%nat ->
    RowScale.ways n k=(2^b)%nat ->
    RowScale.ways m k=(2^(b+t*k))%nat ->
    qualifies k (bits t) (Z.of_nat n).
Proof.
  intros L U X Y. split;[lia|]. exists (Z.of_nat m);split;[lia|].
  rewrite !poly_eq,Y,X,Nat.pow_add_r,Nat.pow_mul_r,!Nat2Z.inj_mul,!Nat2Z.inj_pow.
  unfold bits;change (Z.of_nat 2) with 2;ring.
Qed.

Lemma pack b k t r : (2<=k)%nat -> (0<t)%nat ->
  (forall j,(j<=r)%nat -> realized k (terms b k t j)) ->
  exists xs:list Z, NoDup xs /\ length xs=r /\
    forall x, In x xs -> qualifies k (bits t) x /\
       exists j,(j<r)%nat /\ poly k x=fact k*bits (terms b k t j).
Proof.
  intros K T. induction r;intro A.
  - exists [];split;[constructor|]. split;[reflexivity|]. intros x I. contradiction.
  - destruct (IHr ltac:(intros;apply A;lia)) as [xs [N [L H]]].
    destruct (A r ltac:(lia)) as [u [U E]].
    destruct (A (S r) ltac:(lia)) as [v [V F]].
    replace (terms b k t (S r)) with (terms b k t r+t*k)%nat in F by (unfold terms;ring).
    assert (P:poly k (Z.of_nat u)=fact k*bits (terms b k t r))
      by (rewrite poly_eq,E,Nat2Z.inj_pow;reflexivity).
    exists (Z.of_nat u::xs). split.
    + constructor;[|exact N]. intro I.
      destruct (H _ I) as [_ [j [J B]]]. rewrite P in B.
      apply Z.mul_cancel_l in B;[|pose proof (fac_pos k);lia].
      unfold bits in B. apply Z.pow_inj_r in B;try lia.
      unfold terms in B. assert ((0<t*k)%nat) by nia. nia.
    + split;[cbn [length];lia|]. intros x [<-|I].
      * split;[exact (scaled _ _ _ _ _ U V E F)|]. exists r;split;[lia|assumption].
      * destruct (H _ I) as [G [j [J B]]]. split;[exact G|]. exists j;split;[lia|assumption].
Qed.

Open Scope nat_scope.
Lemma choose_index b k t r : 2<=k ->
 (forall j,j<=r -> realized k (terms b k t j)) \/
 (exists j,j<=r /\ ~realized k (terms b k t j)).
Proof.
  intro K. induction r.
  - destruct (decide_real k (terms b k t 0) ltac:(lia)).
    + left;intros j J;replace j with 0 by lia;assumption.
    + right;exists 0;auto.
  - destruct IHr as [G|[j [J B]]].
    + destruct (decide_real k (terms b k t (S r)) ltac:(lia)).
      * left;intros j J. destruct (le_dec j r);auto. replace j with (S r) by lia;assumption.
      * right;exists (S r);auto.
    + right;exists j;split;[lia|assumption].
Qed.

Theorem nearby_miss k t b : 2<=k -> 0<t ->
    exists i,i<=S (seats k (bits t)) /\ ~realized k (terms b k t i).
Proof.
  intros K T. destruct (choose_index b k t (S (seats k (bits t))) K) as [A|W];[|exact W].
  destruct (pack _ _ _ _ K T A) as [xs [N [L X]]].
  assert (P:(1<bits t)%Z) by (unfold bits;apply Z.pow_gt_1;lia).
  assert (E:Z.Even (bits t)).
  { destruct t;[lia|]. exists (bits t). unfold bits. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. ring. }
  pose proof (finite_pairs k _ _ K P E N (fun x H=>proj1 (X x H))). lia.
Qed.
