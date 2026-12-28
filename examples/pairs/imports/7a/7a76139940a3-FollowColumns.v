(* Every column at a power-of-two allowance has one surviving child.
   Follow just that child starting from each offset, as in Gen 1 Advance. *)
From Stdlib Require Import List Arith PeanoNat ZArith Lia.
Require Import PublicCounter ShiftedRow BinaryRows.
Import ListNotations.

Definition choose (k b:nat) (x:Z) :=
  if passes k (S b) x then x else (x+period k b)%Z.
Fixpoint lane m x b :=
  match b with
  | O=>x
  | S j=>choose (pow m) j (lane m x j)
  end.
Definition lanes m u b := map (fun x=>lane m x b) (grid (pow m) (Z.of_nat u)).
Definition first_columns m u b :=
  Z.to_nat (pick (Z.of_nat u+period (pow m) b)%Z (lanes m u b)).
Definition earlier_jump m u := first_columns m u (size u (pow m)).

Lemma switch m b n (H:raw (pow m) n b) :
  passes (pow m) (S b) (Z.of_nat n+period (pow m) b)%Z=
    negb (passes (pow m) (S b) (Z.of_nat n)).
Proof.
  rewrite period_nat,<-Nat2Z.inj_add.
  apply Bool.eq_true_iff_eq. rewrite Bool.negb_true_iff,<-Bool.not_true_iff_false,!passes_nat.
  unfold raw in *. destruct H as [v V].
  pose proof (power m) as P.
  destruct (lift m b n (S (pow m)) ltac:(lia)) as [q Q].
  unfold error in Q. replace (S (pow m)-pow m) with 1 in Q by lia.
  unfold span_at. replace (Nat.log2 (pow m)) with m by (unfold pow;rewrite Nat.log2_pow2;lia).
  rewrite row1,unit_step in Q. rewrite unit_step. pose proof (positive b) as T.
  split.
  - intros [u U] [r R]. assert ((2*(u-r-q)=1)%Z).
    { apply (proj1 (Z.mul_cancel_r _ _ (unit b) ltac:(lia))). nia. } lia.
  - intros D. pose proof (Z.div_mod v 2 ltac:(lia)). pose proof (Z.mod_pos_bound v 2 ltac:(lia)).
    destruct (Z.eq_dec (v mod 2) 0) as [E|E].
    + exfalso. apply D. exists (v/2)%Z. replace v with (2*(v/2))%Z in V by lia. nia.
    + exists (v/2+q+1)%Z. replace v with (2*(v/2)+1)%Z in V by lia. nia.
Qed.

Lemma in_next m u b y :
 In y (tree (pow m) (Z.of_nat u) (S b)) <->
 In y (map (choose (pow m) b) (tree (pow m) (Z.of_nat u) b)).
Proof.
  pose proof (tree_spec (pow m) u b (power m)) as D.
  cbn [tree]. rewrite filter_In. unfold extend. rewrite in_app_iff,!in_map_iff.
  split.
  - intros [[Y|(x&<-&X)] T].
    + exists y. unfold choose. now rewrite T.
    + exists x. split;[|assumption].
      apply D in X as (n&->&_&H). rewrite (switch _ _ _ H) in T. unfold choose.
      apply Bool.negb_true_iff in T. now rewrite T.
  - intros (x&<-&X). unfold choose. destruct (passes (pow m) (S b) x) eqn:E.
    + split;[now left|assumption].
    + split;[right;now exists x|]. apply D in X as (n&->&_&H). rewrite (switch _ _ _ H),E. reflexivity.
Qed.

Lemma lane_spec m u b y :
 In y (tree (pow m) (Z.of_nat u) b) <-> In y (lanes m u b).
Proof.
  revert y. induction b as [|b ih];intro y.
  - unfold lanes. cbn [tree lane]. now rewrite map_id.
  - rewrite in_next,in_map_iff. unfold lanes in *. cbn [lane]. rewrite in_map_iff.
    split.
    + intros (x&E&X). apply ih in X. apply in_map_iff in X as (z&<-&Z). now exists z.
    + intros (x&E&X). exists (lane m x b). split;[exact E|apply ih;apply in_map_iff;now exists x].
Qed.

Lemma left_bound h xs ys : (forall z,In z xs -> In z ys) -> (pick h ys<=pick h xs)%Z.
Proof.
  intro C. destruct (pick_spec h xs) as [[E|E] _],(pick_spec h ys) as [_ [L M]].
  - rewrite E. exact L.
  - exact (M _ (C _ E)).
Qed.

Theorem agree m u : jump (pow m) u=earlier_jump m u.
Proof.
  unfold jump,jumpZ,firstZ,earlier_jump,first_columns. rewrite exact_prec. f_equal.
  apply Z.le_antisymm;apply left_bound;intros x E;now apply lane_spec.
Qed.
