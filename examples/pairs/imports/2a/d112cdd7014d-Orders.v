(* Only the fifteen candidate positions require direct checks. *)
From Stdlib Require Import Arith PeanoNat Lia List Bool.
Require Import Track Edges.
Import ListNotations.

Definition descending : Plan := fun i=>(34-2*i) mod 17.
Definition rev (s:Plan) : Plan := fun i=>s (17-i).
Definition backwards := rev descending.
Definition shortest : Plan := fun i=>(17-i) mod 17.
Definition check s := forallb (fun j=> forallb
   (fun i=>negb (tag s i=?tag s j)) (seq 0 j)) (seq 0 17).

Lemma checked s : check s=true -> valid s.
Proof.
  unfold check. rewrite forallb_forall. intros G i j I L.
  specialize (G j ltac:(apply in_seq;lia)). apply forallb_forall with (x:=i) in G;
    [now rewrite Bool.negb_true_iff,Nat.eqb_neq in G|apply in_seq;lia].
Qed.
Definition pair_ok t :=
  if ((t=?7)||(t=?8))%bool then true else
  (check (prototype t) &&
   (512 <? price (prototype t)) && (512 <? price (swap (prototype t) t)))%bool.
Lemma controls : forallb pair_ok (seq 1 15)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma witness t (T:neighbor t) (N:~middle t) :
   valid (prototype t) /\ high (prototype t) /\ high (swap (prototype t) t).
Proof.
  pose proof controls as Q. unfold neighbor in T. unfold middle in N.
  apply forallb_forall with (x:=t) in Q;[|apply in_seq;lia].
  unfold pair_ok in Q.
  rewrite (proj2 (Nat.eqb_neq t 7) ltac:(tauto)),(proj2 (Nat.eqb_neq t 8) ltac:(tauto)) in Q.
  cbn [orb] in Q. rewrite !Bool.andb_true_iff,!Nat.ltb_lt in Q.
  split;[apply checked;tauto|unfold high;tauto].
Qed.
Lemma from_template s v t (T:neighbor t) (H:paired s v t)
    (N:~middle t) (E:same s (prototype t)) : high s /\ high v.
Proof.
  pose proof (witness _ T N) as [_ [A B]]. unfold high.
  rewrite (same_price s _ E),(same_price v _ (transfer s v _ t T H E)). now split.
Qed.

Theorem classification s t (V:valid s) (T:neighbor t) :
  high s /\ high (swap s t) <->
    ~middle t /\ (same s (prototype t) \/ same (swap s t) (prototype t)).
Proof.
  pose proof (exchange s t T) as H. split.
  - intros [A B]. exact (forced s _ _ T H (path s V A) (path _ (preserved _ _ T V) B)).
  - intros [N [E|E]].
    + exact (from_template _ _ _ T H N E).
    + destruct (from_template _ _ _ T (reverse _ _ _ H) N E);tauto.
Qed.

Definition reliable t := forall s,valid s->high s->accepts (swap s t) 512.

Theorem central t (T:neighbor t) : reliable t <-> middle t.
Proof.
  split.
  - intro G. destruct (Nat.eq_dec t 7);[now left|].
    destruct (Nat.eq_dec t 8);[now right|].
    assert (N:~middle t) by (unfold middle;lia).
    destruct (witness t T N) as (V&H&L).
    pose proof (proj1 (optimum _ _ (allowed _ (preserved _ _ T V))) (G _ V H)).
    unfold high in L. lia.
  - intros M s V H. apply optimum;[apply allowed;now apply preserved|].
    destruct (le_dec (price (swap s t)) 512) as [Y|Y];[assumption|exfalso].
    exact ((proj1 (proj1 (classification s t V T) (conj H (proj1 (Nat.nle_gt _ _) Y)))) M).
Qed.

Lemma endpoints : valid descending /\ valid backwards /\ valid shortest /\
  price descending=529 /\ price backwards=321 /\ price shortest=273.
Proof.
  split;[apply checked;vm_compute;reflexivity|].
  split;[apply checked;vm_compute;reflexivity|].
  split;[apply checked;vm_compute;reflexivity|]. vm_compute;repeat split;reflexivity.
Qed.

Local Opaque start.
Lemma span s : 273<=price s<=529.
Proof.
  pose proof (advance_bound s 0 16 ltac:(lia)) as H. change (start s 0) with 0 in H.
  pose proof (ceiling s 16). unfold price. lia.
Qed.
