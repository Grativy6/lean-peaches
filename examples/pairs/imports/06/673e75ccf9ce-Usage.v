(* Distinct residues including the sentinel mean label zero is
   never joined and each label 1..16 is joined exactly once. *)
From Stdlib Require Import Arith PeanoNat List Lia.
Require Import Track Edges Orders.

Definition ledger s := map (tag s) (seq 0 17).
Definition uses s a := count_occ Nat.eq_dec (map (tag s) (seq 1 16)) a.
Definition identical s v := forall a,a<17->uses s a=uses v a.
Definition stock s := forall a,a<17->count_occ Nat.eq_dec (ledger s) a=1.

Lemma inside s a : In a (ledger s) -> a<17.
Proof.
  intro H. apply in_map_iff in H as [i [<- _]]. apply good.
Qed.
Lemma char s : valid s <-> NoDup (ledger s).
Proof.
  rewrite (NoDup_nth (ledger s) (tag s 0)). unfold ledger.
  rewrite length_map,length_seq. split.
  - intros H i j I J eq. rewrite !map_nth,!seq_nth in eq by lia.
    rewrite !Nat.add_0_l in eq.
    destruct (Nat.lt_ge_cases i j);[exfalso;apply (H i j);auto;lia|].
    destruct (Nat.lt_ge_cases j i);[exfalso;apply (H j i);auto;lia|lia].
  - intros H i j L J eq. specialize (H i j ltac:(lia) ltac:(lia)).
    rewrite !map_nth,!seq_nth,!Nat.add_0_l,eq in H by lia. lia.
Qed.

Lemma full s : valid s <-> stock s.
Proof.
  rewrite char. split.
  - intros D a L. apply (proj1 (NoDup_count_occ' Nat.eq_dec (ledger s)) D).
    assert (S0:incl (ledger s) (seq 0 17)).
    { intros x X. apply in_seq. pose proof (inside s x X);lia. }
    assert (E:incl (seq 0 17) (ledger s)).
    { apply NoDup_length_incl;[assumption|unfold ledger;rewrite length_map;lia|exact S0]. }
    apply E,in_seq;lia.
  - intro H. apply (proj2 (NoDup_count_occ' Nat.eq_dec (ledger s))).
    intros a I. exact (H a (inside s a I)).
Qed.
Lemma first s a :
    count_occ Nat.eq_dec (ledger s) a=(if Nat.eq_dec 0 a then S (uses s a) else uses s a).
Proof. reflexivity. Qed.
Theorem counts s : valid s <-> identical s descending.
Proof.
  pose proof (proj1 (full descending) (proj1 endpoints)) as D.
  rewrite full. split;intros H a L;specialize (H a L);specialize (D a L).
  - rewrite first in H,D. destruct (Nat.eq_dec 0 a);lia.
  - rewrite first in D|-*. now rewrite H.
Qed.
Theorem unchanged s t (V:valid s) (T:neighbor t) : identical s (swap s t).
Proof.
  pose proof (proj1 (counts _) (preserved s t T V)) as A.
  pose proof (proj1 (counts _) V) as B.
  intros i I. now rewrite (A i I),(B i I).
Qed.
