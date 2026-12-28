(* Count thresholds for the showcased plan, including non-adjacent swaps. *)
From Stdlib Require Import PeanoNat Arith Bool List Lia.
Require Import Track Edges Orders LocalRule.
Import ListNotations.
Definition change (i j: nat) : Plan :=
  fun t=>descending (if t=?i then j else if t=?j then i else t).
Definition verify i j :=
  (check (change i j) &&
   (if i=?15 then price (change i j)=?514 else price (change i j)<=?512))%bool.

Lemma cases : forallb (fun i=>forallb (verify i) (seq (S i) (16-i))) (seq 1 15)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem pairs i j (L:1<=i<j) (U:j<=16) :
  valid (change i j) /\ (accepts (change i j) 512 <-> i<>15) /\
  (i=15 -> price (change i j)=514).
Proof.
  pose proof cases as H. apply forallb_forall with (x:=i) in H;[|apply in_seq;lia].
  apply forallb_forall with (x:=j) in H;[|apply in_seq;lia].
  unfold verify in H. apply Bool.andb_true_iff in H as [A B]. apply checked in A.
  rewrite optimum by (now apply allowed).
  destruct (Nat.eqb_spec i 15);[apply Nat.eqb_eq in B|apply Nat.leb_le in B];split;[exact A|lia|exact A|lia].
Qed.
Theorem adjacent i (L:1<=i<15) : price (swap descending i)=512.
Proof.
  assert (V:forallb (fun j=>price (swap descending j)=?512) (seq 1 14)=true)
    by (vm_compute;reflexivity).
  apply forallb_forall with (x:=i) in V;[now apply Nat.eqb_eq|apply in_seq;lia].
Qed.
Theorem distinct t (T:neighbor t) (H:~middle t) :
  ~same (prototype t) (swap (prototype t) t).
Proof.
  destruct (witness _ T H) as [V _]. destruct (exchange (prototype t) t T) as [_ [E _]].
  intro A. unfold neighbor in T. specialize (A t ltac:(lia)). rewrite <-E in A.
  exact (V t (S t) ltac:(lia) ltac:(lia) A).
Qed.
