From Stdlib Require Import Arith ZArith Lia List.
Require Import Distance27 Fixed27 Delivered Core27.
Import ListNotations.
Open Scope Z_scope.
Open Scope bool_scope.

Definition informative := [22;23;24;25;26;27;29;31;32;33;34].
Definition five := [23;25;26;27;31].
Definition separates p := only p /\ ~all_counts p.
Definition menu := subsets informative.
Definition singles := filter (fun p => (397594<=?stride p) && (stride p<?444014)) menu.
Definition sizeFive limit :=
  length (filter (fun p=>((length p =? 5)%nat && (limit <=?stride p))) menu).

Lemma part p q : In p (subsets q) -> incl p q.
Proof.
  revert p. induction q as [|x q ih];intros p h.
  - destruct h as [<-|[]]. apply incl_refl.
  - cbn [subsets] in h. apply in_app_iff in h. destruct h as [e|e].
    + intros m a. right. now apply (ih p e).
    + apply in_map_iff in e. destruct e as [l [<- e]].
      intros m [<-|a];[now left|right;now apply (ih l e)].
Qed.
Lemma inside p : In p menu -> valid p.
Proof.
  intros h i m. pose proof (part _ _ h _ m) as M. cbn [informative In] in M. lia.
Qed.
Lemma singles_iff p : In p singles <-> In p menu /\ separates p.
Proof.
  unfold singles,separates. rewrite filter_In,Bool.andb_true_iff,Z.leb_le,Z.ltb_lt.
  split;intros [E h];split;try assumption.
  - rewrite (actual_price _ (inside _ E)),(uniform_price _ (inside _ E)). lia.
  - rewrite (actual_price _ (inside _ E)),(uniform_price _ (inside _ E)) in h. lia.
Qed.

Lemma member_five : In five menu.
Proof.
  assert (b:keep informative [22;24;29;32;33;34]=five) by (vm_compute;reflexivity).
  rewrite <-b. apply includes.
Qed.

Theorem difference :
    In five singles /\ stride five=417105 /\ permitted 888031 /\ permitted 1305136 /\
    same five 888031 1305136.
Proof.
  pose proof (inside _ member_five) as V.
  assert (a:stride five=417105) by (vm_compute;reflexivity).
  rewrite singles_iff,(spaced _ V). unfold separates,permitted.
  rewrite (actual_price _ V),(uniform_price _ V),a. split.
  - split;[exact member_five|lia].
  - repeat split;try lia. exists (-1). ring.
Qed.

Theorem census :
   length menu=2048%nat /\ length singles=10%nat /\ sizeFive 397594=114%nat /\
   sizeFive 444014=111%nat /\
   forallb (fun p => (negb ((length p<=?4)%nat) || (stride p<=?351509))) menu=true.
Proof. vm_compute;auto. Qed.

Theorem minimum p : In p menu -> only p -> (5<=length p)%nat.
Proof.
  intros h u. pose proof (proj1 (actual_price _ (inside _ h)) u) as fee.
  destruct census as [_ [_ [_ [_ b]]]].
  pose proof (proj1 (forallb_forall _ _) b p h) as l.
  apply Bool.orb_true_iff in l. destruct l as [a|a].
  - apply Bool.negb_true_iff in a. apply Nat.leb_gt in a. lia.
  - apply Z.leb_le in a. lia.
Qed.
