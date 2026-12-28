(* The price lists are explicit. The converse uses the price lower bound
   for all schedules, even the ones not in the compressed search. *)
From Stdlib Require Import List Arith Bool Permutation Lia.
Require Import Covers16 Pieces16 Good16 Once16 Rates16 Cheap16 AtMost16 Eight16 Lone16.
Import ListNotations.
Open Scope bool_scope.

Definition low (xs:list nat) x := if existsb (Nat.eqb x) xs then 1+x else 80+x.
Definition raise y x := if x=?y then 2000 else x+1.
Definition center x := existsb (Nat.eqb x) [1;16;49;64;32;33].
Definition sale y x := if x=?y then 1 else if center x then 40+x else 120+x.
Definition best p xs := forallb
  (fun ys=>if list_eq_dec Nat.eq_dec ys xs then true else bill p xs <? bill p ys) pure.
Definition proof_at p xs := checkRate p && best p xs.
Lemma fixed_five : proof_at (low a4) a && proof_at (low b4) b && proof_at (low c4) c &&
   proof_at (raise 16) relay && proof_at (raise 49) mirror=true.
Proof. vm_compute;reflexivity. Qed.
Lemma reduced : forallb (fun x=>proof_at (sale x) (repeated x)) outposts=true.
Proof. vm_compute;reflexivity. Qed.

Lemma cheaper p xs : best p xs=true -> forall ys,In ys pure ->
  ys=xs \/ bill p xs<bill p ys.
Proof.
  intros h ys m. pose proof (proj1 (forallb_forall _ _) h _ m) as z. cbn beta in z.
  destruct (list_eq_dec Nat.eq_dec ys xs) as [e|e];[now left|right;now apply Nat.ltb_lt].
Qed.
Lemma earn p xs : In xs pure -> proof_at p xs=true -> possible xs.
Proof.
  intros i h. apply Bool.andb_true_iff in h. destruct h as [x a0]. exists p.
  split;[now apply rate_sound|]. split.
  - split;[now apply pure_small|]. split;[reflexivity|]. apply price. intros ys m.
    destruct (cheaper _ _ a0 _ m) as [-> | l];lia.
  - apply forced. intros ys m h2. destruct (cheaper _ _ a0 _ m) as [-> | l];[apply Permutation_refl|lia].
Qed.

Lemma expand xs ys : Permutation xs ys -> possible ys -> possible xs.
Proof.
  intros perm [p [u [[ [W N] [_ H]] only]]]. exists p. split;[assumption|].
  unfold lone. rewrite (rearrange p _ _ perm). split.
  - split.
    + split;[exact (exchange _ _ _ (Permutation_sym perm) W)|now rewrite (Permutation_length perm)].
    + split;[exact (rearrange p _ _ perm)|assumption].
  - intros zs h. exact (Permutation_trans (only _ h) (Permutation_sym perm)).
Qed.

Lemma unpack5 a b c d e : a&&b&&c&&d&&e=true ->
    a=true /\ b=true /\ c=true /\ d=true /\ e=true.
Proof. rewrite !Bool.andb_true_iff. tauto. Qed.

Lemma abstract_cases (m:list nat) (P:list nat->Prop) :
  P a -> P b -> P c -> P relay -> P mirror ->
  (forall x,In x m -> P (repeated x)) ->
  forall xs,In xs (a::b::c::relay::mirror::map repeated m) -> P xs.
Proof.
  intros A B C D E F xs [<-|[<-|[<-|[<-|[<-|h]]]]];try assumption.
  apply in_map_iff in h. destruct h as [x [<- i]]. exact (F _ i).
Qed.

Lemma pure_possible : forall xs, In xs pure -> possible xs.
Proof.
  destruct (unpack5 _ _ _ _ _ fixed_five) as [A [B [C [D E]]]].
  destruct seats as [u [v [w [r [s t]]]]].
  refine (abstract_cases outposts possible (earn _ _ u A) (earn _ _ v B)
    (earn _ _ w C) (earn _ _ r D) (earn _ _ s E) _).
  intros x m. exact (earn (sale x) _ (t _ m) (proj1 (forallb_forall _ _) reduced _ m)).
Qed.

Theorem iff_pure xs : possible xs <-> sameKey xs.
Proof.
  split.
  - intros [p [_ h]]. exact (attained p _ h).
  - intros [ys [m e]]. exact (expand _ _ e (pure_possible _ m)).
Qed.

Theorem count_lone : exactCount possible 61.
Proof.
  exists pure. split;[exact iff_pure|]. split.
  - apply once. vm_compute;reflexivity.
  - vm_compute;reflexivity.
Qed.
