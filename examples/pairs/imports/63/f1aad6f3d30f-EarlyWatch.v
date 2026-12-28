(* The earlier screen reads two paths of the actual degree symbols.
   A path can stop early. A surviving pair must eventually separate and
   the two tests for loss and for continued travel are kept distinct. *)
From Stdlib Require Import ZArith Arith Lia Bool.
Require Import ReadingLayer LayerProbe PolynomialRows.
Open Scope Z_scope.
Open Scope bool_scope.

Definition split_pair (u v:nat) :=
   (u,v)<>(3%nat,1%nat) /\ (u,v)<>(1%nat,3%nat) /\ (u,v)<>(1%nat,1%nat).

Inductive done (k:nat) : Z->nat->nat->Prop :=
 | halt a d t u v : symbol k a (S d) u ->
       symbol k (a+bits d) (S d) v -> split_pair u v -> done k a d (S t)
 | left a d t : symbol k a (S d) 3 -> symbol k (a+bits d) (S d) 1 ->
       done k a (S d) t -> done k a d (S t)
 | right a d t : symbol k a (S d) 1 -> symbol k (a+bits d) (S d) 3 ->
       done k (a+bits d) (S d) t -> done k a d (S t).

Definition path k t := done k 138 8 t.
Lemma odd_proof k : odd_list (Z.of_nat k)=true -> path k 38.
Proof.
  unfold odd_list. rewrite !andb_true_iff;intros [[[A B] C] D].
  apply left;[exact (confirms _ _ _ _ _ A)|exact (confirms _ _ _ _ _ B)|].
  eapply halt;[exact (confirms _ _ _ _ _ C)|exact (confirms _ _ _ _ _ D)|].
  unfold split_pair;repeat split;discriminate.
Qed.

Lemma even_proof k : even_list (Z.of_nat k)=true -> path k 38.
Proof.
  unfold even_list;rewrite !andb_true_iff;intros [[[[[[[A B] C] D] E] F] G] H].
  apply left;[exact (confirms _ _ _ _ _ A)|exact (confirms _ _ _ _ _ B)|].
  apply left;[exact (confirms _ _ _ _ _ C)|exact (confirms _ _ _ _ _ D)|].
  apply right;[exact (confirms _ _ _ _ _ E)|exact (confirms _ _ _ _ _ F)|].
  eapply halt;[exact (confirms _ _ _ _ _ G)|exact (confirms _ _ _ _ _ H)|].
  unfold split_pair;repeat split;discriminate.
Qed.

Definition paths s :=
    Z.of_nat s mod 128=47 /\ path (s+31)%nat 38 /\ path (s+12)%nat 38.
Definition late s := Z.of_nat s mod bits 74=7699581298329487665199 /\
    Z.of_nat s mod bits 77<>7699581298329487665199.
Definition survives s := paths s /\ ~late s.

Definition good (b:Z) :=
  (b mod 128=?47) && odd_list (b+12) && even_list (b+31) &&
   negb ((b mod bits 74=?7699581298329487665199) &&
       negb (b mod bits 77=?7699581298329487665199)).
Theorem accepted s : good (Z.of_nat s)=true -> survives s.
Proof.
  unfold good;rewrite andb_true_iff,andb_true_iff,andb_true_iff,Z.eqb_eq.
  intros [[[A B] C] D]. split.
  - split;[exact A|]. split;[apply even_proof|apply odd_proof];rewrite Nat2Z.inj_add;assumption.
  - unfold late. intros [X Y]. rewrite X,Z.eqb_refl in D. apply Z.eqb_neq in Y.
    rewrite Y in D;discriminate.
Qed.
