(* A direct computation at the actual large inputs. Values are checked
   through index 28, after which symbol stability is a theorem. *)
From Stdlib Require Import List ZArith Lia Arith Bool.
Require Import PolynomialRows SplitRows ScaledRows Segment ReadingLayer
        MixedTail SmallWeights LowTape ValueColumn.
Import ListNotations.
Open Scope bool_scope.
Open Scope Z_scope.

Definition rows_near m p q := forall j,close m (atC p j) (atC q j).
Lemma same_rows m p : rows_near m p p.
Proof. intro;apply ValueColumn.same. Qed.
Lemma sum_rows m p q r s : rows_near m p r -> rows_near m q s ->
   rows_near m (blend p q) (blend r s).
Proof. intros A B j;rewrite !blend_at;apply add_two;auto. Qed.
Lemma mult_rows m c d p q : close m c d -> rows_near m p q ->
  rows_near m (scaled c p) (scaled d q).
Proof. intros T U j;rewrite !scale_at;apply mult_two;auto. Qed.
Lemma lift_rows m a d i p q : rows_near m p q ->
  rows_near m (liftX a d i p) (liftX a d i q).
Proof.
  intros A [|j].
  - rewrite !first;apply mult_two;[apply ValueColumn.same|apply A].
  - rewrite !ReadingLayer.next;apply add_two;apply mult_two;[apply ValueColumn.same|apply A|apply ValueColumn.same|apply A].
Qed.

Fixpoint short a d n (ws:list Z) : tape :=
 match n with
 | O=>[1]
 | S i=>blend (liftX a d n (short a d i (tl ws))) (scaled (hd 0 ws) (base a d n))
 end.
Lemma near_short m k a d n ws : SmallWeights.aligned k m n ws ->
  rows_near m (short a d n ws) (headrow k a d n).
Proof.
  revert ws;induction n as [|i I];intros ws U;[apply same_rows|].
  destruct ws as [|w ws];[destruct U as [X _];discriminate|].
  destruct (strip_head _ _ _ _ _ U) as [G T].
  apply sum_rows.
  - apply lift_rows;exact (I ws T).
  - apply mult_rows;[exact G|apply same_rows].
Qed.
Lemma close_div m x y v : close m x y -> (v<=m)%nat ->
   ((bits v | x) <-> (bits v | y)).
Proof.
  intros H B;pose proof (lower _ _ _ B H) as T;split;intro D.
  - replace y with (x-(x-y)) by ring;now apply Z.divide_sub_r.
  - replace x with (y+(x-y)) by ring;now apply Z.divide_add_r.
Qed.

Definition test v j (p:tape) :=
  negb (fits (S v) (atC p j)) &&
  forallb (fun n=>fits v (atC p n) &&
      (Nat.leb n j || fits (S v) (atC p n))) (seq 0 (length p)).

Lemma outside p n : (length p<=n)%nat -> atC p n=0.
Proof. apply nth_overflow. Qed.

Lemma find_edge v j p q : rows_near (S v) p q ->
   test v j p=true -> edge v j q.
Proof.
  intros M H. unfold test in H;rewrite andb_true_iff,negb_true_iff,forallb_forall in H.
  destruct H as [U L]. split.
  - intro i. apply (close_div _ _ _ v (M i) ltac:(lia)).
    destruct (lt_dec i (length p)) as [T|T].
    + specialize (L i ltac:(apply in_seq;split;[apply Nat.le_0_l|exact T])).
      apply fits_ok. now apply andb_true_iff in L.
    + rewrite outside by lia;apply Z.divide_0_r.
  - split.
    + intro A. apply (close_div _ _ _ _ (M j) (le_n _)) in A.
      unfold fits,cap in U. apply Z.eqb_neq in U. rewrite Z.land_ones in U by lia.
      apply U,(proj2 (Z.mod_divide _ _ (nonzero (S v))));assumption.
    + intros i G. apply (close_div _ _ _ _ (M i) (le_n _)).
      destruct (lt_dec i (length p)) as [T|T].
      * specialize (L i ltac:(apply in_seq;lia)).
        apply andb_true_iff in L as [_ J];apply orb_true_iff in J as [J|J].
        -- apply Nat.leb_le in J;lia.
        -- apply fits_ok,J.
      * rewrite outside by lia;apply Z.divide_0_r.
Qed.

Definition marks b a d v j : bool :=
  (28<=?b) && Nat.leb (v+d) (28+fee a d 29) &&
  Nat.eqb (samples a d 28) 0 &&
  test v j (short a d 28 (SmallWeights.table b (S v) 28)).
Theorem confirms k a d v j :
   marks (Z.of_nat k) a d v j=true -> symbol k a d (S j).
Proof.
  unfold marks. rewrite !andb_true_iff,Z.leb_le,Nat.leb_le,Nat.eqb_eq.
  intros [[[A B] N] T]. apply (threshold _ _ _ 28);[lia|].
  exists v,j;split;[exact B|]. split.
  - exact (find_edge v j _ _ (near_short _ _ _ _ _ _ (SmallWeights.certified k _ 28)) T).
  - lia.
Qed.

(* All symbol checks use the 28-step prefix even at the deepest split. *)
Definition odd_list b :=
   marks b 138 9 38 2 && marks b 394 9 36 0 &&
   marks b 138 10 39 1 && marks b 650 10 39 1.
Definition even_list b :=
   marks b 138 9 38 2 && marks b 394 9 36 0 &&
   marks b 138 10 40 2 && marks b 650 10 38 0 &&
   marks b 138 11 40 0 && marks b 1162 11 42 2 &&
   marks b 1162 12 43 1 && marks b 3210 12 43 1.
