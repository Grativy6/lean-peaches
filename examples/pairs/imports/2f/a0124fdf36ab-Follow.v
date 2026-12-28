(* A fully adaptive lamp reads the earlier answers. A world earns one
   when it follows a singleton transcript. This lookup criterion checks
   both completeness on singletons and soundness for every other world. *)
From Stdlib Require Import List Arith Lia Bool PeanoNat.
Require Import VoteOverlap Paths Middle LampDesk AllLit.
Import ListNotations.

Definition Reader := nat->mask->nat->bool.
Fixpoint past (t:Reader) d i :=
  match d with
  | 0=>[]
  | S k=>let a:=past t k i in a++[t k a i]
  end.
Definition matches (t:Reader) i k (w:World) :=
  t k (past t k i) i=true <-> exists j,w j /\ t k (past t k i) j=true.
Definition adaptive n d :=
  exists t:Reader, forall i,i<n -> forall w:World,(forall j,w j -> j<n) ->
    (forall k,k<S d -> matches t i k w) -> one w.

Lemma width t d i : length (past t d i)=d.
Proof. induction d;[easy|cbn;rewrite length_app,IHd;cbn;lia]. Qed.
Lemma equal_past t d i j : past t d i=past t d j ->
   forall k,k<d -> t k (past t k i) i = t k (past t k i) j.
Proof.
  induction d;intros E k K;[lia|].
  cbn [past] in E. apply app_inj_tail in E as [A B].
  destruct (Nat.eq_dec d k) as [->|ne];[rewrite A in B|- *;easy|apply IHd;easy || lia].
Qed.
Lemma turn n t d i j :
  i<n -> j<n -> past t d i=past t d j ->
  (t d (past t d i) j=true -> t d (past t d i) i=true) ->
  (forall w:World,(forall x,w x -> x<n) ->
    (forall k,k<S d -> matches t i k w) -> one w) -> i=j.
Proof.
  intros I J E A C.
  assert (O : one (fun x=>x=i \/ x=j)).
  { apply C;[intros x [-> | ->];easy|]. intros k K. split.
    - intro L. exists i;auto.
    - intros [x [[-> | ->] L]];[easy|].
      destruct (Nat.eq_dec d k) as [->|ne];[auto|]. rewrite (equal_past _ _ _ _ E k ltac:(lia));easy. }
  destruct O as [x [_ U]]. transitivity x;[apply U|symmetry;apply U];auto.
Qed.
Lemma ceiling n d : adaptive n d -> n<=2^d.
Proof.
  intros [t C]. set (xs:=map (past t d) (seq 0 n)).
  assert (N : NoDup xs).
  { apply coded;[apply seq_NoDup|]. intros i j I J E. apply in_seq in I,J.
    destruct (Bool.bool_dec (t d (past t d i) i) true).
    - apply (turn n t d i j ltac:(lia) ltac:(lia) E);[auto|apply C;lia].
    - symmetry. apply (turn n t d j i ltac:(lia) ltac:(lia) (eq_sym E));[rewrite <-E;tauto|apply C;lia]. }
  assert (L : forall x,In x xs -> length x=d).
  { intros x X. apply in_map_iff in X as [i [<- _]];apply width. }
  pose proof (number d xs N L) as E. unfold xs at 2 in E. rewrite length_map,length_seq in E.
  pose proof (constant d 1) as F. rewrite Nat.mul_1_r in F. rewrite <-E,<-F. apply compare_cube.
  intros. apply increase. intros;apply size1.
Qed.

Definition scheme d p : Reader :=
  fun k a i=>if k<?d then nth k (first p i) false else ask p (pick p a) i.
Lemma cut (x:mask) k : k<length x ->
  firstn (S k) x=firstn k x++[nth k x false].
Proof.
  revert k. induction x;intros [|k] l;cbn in *;try lia;auto.
  f_equal;apply IHx;lia.
Qed.
Lemma early d p i k : length (first p i)=d -> k<=d ->
  past (scheme d p) k i = firstn k (first p i).
Proof.
  intros L. induction k;intro K;[easy|].
  cbn [past]. rewrite IHk,cut by lia. unfold scheme.
  destruct (Nat.ltb_spec k d);easy || lia.
Qed.
Lemma attainable n d q p : valid n d q p -> adaptive n d.
Proof.
  intros [L [B C]]. exists (scheme d p). intros i I w W U. apply (proj2 (C i I) w).
  split;[easy|]. split.
  - intro k. destruct (Nat.ltb_spec k d).
    + specialize (U k ltac:(lia)). unfold matches,scheme in U. destruct (Nat.ltb_spec k d);easy || lia.
    + unfold on. rewrite nth_overflow by (rewrite L;easy).
      split;[discriminate|]. intros [j [J V]]. rewrite nth_overflow in V by (rewrite L by auto;easy).
      discriminate.
  - specialize (U d ltac:(lia)). unfold matches in U.
    rewrite (early d p i d (L i I) (Nat.le_refl d)) in U.
    replace (firstn d (first p i)) with (first p i) in U.
    + unfold scheme in U. rewrite Nat.ltb_irrefl in U;exact U.
    + pose proof (firstn_all (first p i)) as A. rewrite L in A by easy;easy.
Qed.
Theorem adaptive_iff n d : adaptive n d <-> n<=2^d.
Proof.
  split;[apply ceiling|]. intro H.
  pose proof (proj2 (full_iff d (S d) ltac:(lia)) ltac:(lia)) as F.
  rewrite capacity in F by lia.
  apply (attainable n d (S d) (survey d (S d))),build;lia.
Qed.
