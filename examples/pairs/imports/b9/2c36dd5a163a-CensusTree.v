(* Terminal proofs at c=k and the independent tail proof at c<k can share
   the same tree. The low width at which the counts stabilize may be smaller. *)
From Stdlib Require Import ZArith Lia.
Require Import PolynomialRows SplitRows ScaledRows WordScale WordLifts MixedTail
               ExactLists BranchModel OneRegion WholeCount LastRegion.
Open Scope bool_scope.
Open Scope Z_scope.

Definition entry k a d l :=
  if (cutoff l=?k)%nat then
    terminal (Z.of_nat k) a d k (order l) (moving l) && (d<=?55)%nat
  else pass (Z.of_nat k) a d l.
Definition value k a d l :=
  if (cutoff l=?k)%nat then digit (moving l) else bill (Z.of_nat k) a d l.

Fixpoint approve k a d t :=
 match t with
 | finish l=>entry k a d l
 | fork p r=>approve k a (S d) p && approve k (a+bits d) (S d) r
 end.
Fixpoint roots k a d t :=
 match t with
 | finish l=>value k a d l
 | fork p r=>roots k a (S d) p + roots k (a+bits d) (S d) r
 end.

Lemma counting k q t a d :
   approve k a d t=true -> 0<=a<bits d -> (55<=q)%nat ->
   counts (portion k a d q) (roots k a d t).
Proof.
  revert a d;induction t as [l|p I r J];intros a d M A L;cbn [approve roots] in *.
  - unfold entry in M;unfold value. destruct (Nat.eqb _ _).
    + apply Bool.andb_true_iff in M as [P U];apply Nat.leb_le in U.
      exact (final_count k q a d _ _ A ltac:(lia) P).
    + exact (tree_count _ _ _ _ (finish l) M A L).
  - apply Bool.andb_true_iff in M as [X Y].
    assert (N:forall z,portion k a (S d) q z -> portion k (a+bits d) (S d) q z -> False).
    { intros z [_ U] [_ V];pose proof (positive d);lia. }
    eapply recount;[exact (both_lists _ _ _ _ (I _ _ X ltac:(rewrite twice;lia) L)
      (J _ _ Y ltac:(rewrite twice;lia) L) N)| |reflexivity].
    intro z;unfold portion. split.
    + pose proof (word_bounds d z).
      destruct (halves z d);intros [[U V]|[U V]];split;try assumption;lia.
    + intros [G H]. destruct (halves z d);[left|right];split;[exact G|lia|exact G|lia].
Qed.

From Stdlib Require Import List.
Theorem end_list k q t : approve k 0 0 t=true -> (55<=q)%nat -> precise k q (roots k 0 0 t).
Proof.
  intros T Q. destruct (counting k q t 0 O T ltac:(change (0<=0<1);lia) Q)
      as [xs [U [N R]]].
  assert (L:map Z.of_nat (map Z.to_nat xs)=xs).
  { rewrite map_map. change (map (fun z=>Z.of_nat (Z.to_nat z)) xs=xs).
    transitivity (map (fun z:Z=>z) xs);[|apply map_id]. apply map_ext_in;intros z I.
    apply Z2Nat.id. apply R in I. exact (proj1 (seen_range _ _ _ (proj1 I))). }
  exists (map Z.to_nat xs);split.
  - apply (NoDup_map_inv Z.of_nat);now rewrite L.
  - split;[|now rewrite length_map]. intro z;rewrite <-nat_seen,in_map_iff;split.
    + intro E;exists (Z.of_nat z);split;[now rewrite Nat2Z.id|apply R;split;[assumption|apply low0]].
    + intros [u [<- Y]]. apply R in Y. rewrite Z2Nat.id by exact (proj1 (seen_range _ _ _ (proj1 Y))).
      exact (proj1 Y).
Qed.
