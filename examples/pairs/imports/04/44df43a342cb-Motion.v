From Stdlib Require Import Arith PeanoNat ZArith Lia Bool Ring List.
Require Import PolynomialRows SplitRows ThreeCorners Segment ScaledRows WordScale
               MixedTail SmallWeights RawPrefix ReadingLayer.
Require WordLifts FlatRoster.
Import ListNotations.
Open Scope Z_scope.
Require Import HeadDegree DiskBudget Peg.

Definition minus p q := blend p (scaled (-1) q).
Lemma sub_at p q i : atC (minus p q) i=atC p i-atC q i.
Proof. unfold minus. rewrite blend_at,scale_at. ring. Qed.

Definition jump k l a d i := minus (headrow k a d i) (headrow l a d i).
Lemma jump0 k l a d j : atC (jump k l a d 0) j=0.
Proof. unfold jump. rewrite sub_at. reflexivity || apply Z.sub_diag. Qed.
Lemma jump_step k l a d i j :
  atC (jump k l a d (S i)) j =
    atC (liftX a d (S i) (jump k l a d i)) j+
     (weight k (S i)-weight l (S i))*atC (base a d (S i)) j.
Proof.
  unfold jump. rewrite sub_at. cbn [headrow]. rewrite !blend_at,!scale_at.
  destruct j;[rewrite !first|rewrite !ReadingLayer.next];rewrite !sub_at;ring.
Qed.

Lemma linear k l a d t (q:preciseOrder t (delta k l)) :
     floor_at (t+1) (jump k l a d 1).
Proof.
  intro j. rewrite jump_step.
  assert (e:atC (liftX a d 1 (jump k l a d 0)) j=0).
  { destruct j;[rewrite first|rewrite ReadingLayer.next];rewrite !jump0;ring. }
  rewrite e,Z.add_0_l. apply Z.divide_mul_l.
  unfold weight. rewrite !RowScale.one_count. change (phase 1*bits 1) with (-2).
  destruct q as [[v p] _]. unfold delta in p. rewrite concat.
  change (bits 1) with 2. exists (-v). nia.
Qed.

Lemma initial a d w (loc:site w a d) :
    height a d=1%nat /\ height (a-1) d=O /\ height (a-2) d=3%nat.
Proof.
  pose proof (same_low a _ _ O loc ltac:(lia) ltac:(lia)) as x.
  rewrite Nat2Z.inj_0,!Z.sub_0_r in x. split;[exact x|].
  exact (conj (same_low a _ _ 1 loc ltac:(lia) ltac:(lia))
              (same_low a _ _ 2 loc ltac:(lia) ltac:(lia))).
Qed.

Lemma first_base a d w (loc:site w a d) : edge 1 0 (base a d 2).
Proof.
  destruct (initial _ _ _ loc) as [x [y z]].
  assert (one:edge 0 0 [1]).
  { split;[intro;apply Z.divide_1_l|].
    split;[apply (no_bit O)|]. intros [|j] p;[lia|].
    change (bits 1 | atC [] j). rewrite void. apply Z.divide_0_r. }
  pose proof (factor_edge a d 0 _ _ _ one) as first.
  pose proof (factor_edge a d 1 _ _ _ first) as sec.
  unfold tag in sec. rewrite Nat2Z.inj_0,Z.sub_0_r,x in sec.
  change (Z.of_nat 1) with 1 in sec. rewrite y in sec.
  destruct loc as [lo [hi _]]. rewrite (proj2 (Nat.eqb_neq 1 d) ltac:(lia)),(proj2 (Nat.eqb_neq 0 d) ltac:(lia)) in sec.
  exact sec.
Qed.

Lemma second k l a d w t (loc:site w a d) (gt:(0<t)%nat)
    (q:preciseOrder t (delta k l)) : edge (t+2) 0 (jump k l a d 2).
Proof.
  pose proof (factor_floor a d 2 _ _ (linear k l a d t q)) as left.
  change (Z.of_nat 2) with 2 in left. rewrite (proj2 (proj2 (initial _ _ _ loc))) in left.
  pose proof (two_exact _ _ _ gt q) as [yes no].
  destruct (first_base a _ _ loc) as [fl [odd rest]].
  assert (low:forall i,(bits (S (t+2))|atC (liftX a d 2 (jump k l a d 1)) i)).
  { intro j. apply (lower _ (3+(t+1))%nat);[lia|apply left]. }
  split.
  - intro j;rewrite jump_step. apply Z.divide_add_r.
    + apply (lower _ (S (t+2)));[lia|apply low].
    + replace (t+2)%nat with (S t+1)%nat by lia.
      rewrite concat. apply times_dvd;[exact yes|apply fl].
  - split.
    + rewrite jump_step,Z.add_comm. apply keep_odd;[|apply low].
      replace (t+2)%nat with (S t+1)%nat by lia.
      apply times_exact;[apply one_step;split;assumption|exact odd].
    + intros j after;rewrite jump_step. apply Z.divide_add_r;[apply low|].
      replace (S (t+2)) with (S t+2)%nat by lia.
      rewrite concat. apply times_dvd;[exact yes|apply rest;assumption].
Qed.

Definition testOne (i:nat) := (Nat.log2 i+height (138-Z.of_nat i) 8 <=? i+1)%nat.
Lemma slots : forallb testOne (seq 3 143)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma small_bill a d w i (loc:site w a d) (ceiling:(w<=73)%nat)
   (range:(3<=i<=145)%nat) :
   (Nat.log2 i + height (a-Z.of_nat i) d <= i+1)%nat.
Proof.
  destruct (Nat.eq_dec i 138) as [->|ne].
  - change (Z.of_nat 138) with 138. rewrite (proj2 (proj2 loc)).
    change (Nat.log2 138) with 7%nat. lia.
  - rewrite (same_low a w d i loc ltac:(lia) ne).
    apply Nat.leb_le. exact (proj1 (forallb_forall _ _) slots i ltac:(apply in_seq;lia)).
Qed.

Lemma fee_equation a d i : fee a d (S i)=(height (a-Z.of_nat i) d+fee a d i)%nat.
Proof. reflexivity. Qed.
Lemma spread k l a d w t i (loc:site w a d) (cap:(w<=73)%nat)
    (gt:(0<t)%nat) (q:preciseOrder t (delta k l)) (range:(2<=i<=145)%nat) :
    edge (t+fee a d (S i)-2) (samples a d i) (jump k l a d i).
Proof.
  destruct range as [start endAt]. induction start as [|i lo ih].
  - assert (count:samples a d 2=O).
    { cbn [samples]. unfold tag. destruct (initial _ _ _ loc) as [x [y z]].
      change (Z.of_nat 0) with 0. change (Z.of_nat 1) with 1. change (Z.of_nat 2) with 2.
      rewrite Z.sub_0_r,x,y,z. destruct loc as [low [[d0 _] _]].
      rewrite (proj2 (Nat.eqb_neq 3 d) ltac:(lia)),(proj2 (Nat.eqb_neq 0 d) ltac:(lia)),
        (proj2 (Nat.eqb_neq 1 d) ltac:(lia)). reflexivity. }
    assert (f:fee a d 3=4%nat).
    { cbn [fee]. destruct (initial _ _ _ loc) as [x [y z]].
      change (Z.of_nat 0) with 0. change (Z.of_nat 1) with 1. change (Z.of_nat 2) with 2.
      now rewrite Z.sub_0_r,x,y,z. }
    rewrite count,f. replace (t+4-2)%nat with (t+2)%nat by lia. exact (second _ _ _ _ _ _ loc gt q).
  - specialize (ih ltac:(lia)).
    pose proof (factor_edge a d (S i) _ _ _ ih) as F.
    pose proof (small_bill a d w (S i) loc cap ltac:(lia)) as size.
    pose proof (weight_bound k l t (S i) ltac:(lia) (proj1 q)) as A.
    assert (prev:(4<=fee a d (S i))%nat).
    { clear F ih size A. induction lo as [|i l2 I].
      - pose proof (partial _ _ _ 3 loc ltac:(lia)) as L.
        change (fee 138 8 3) with 4%nat in L. change (138<?3)%nat with false in L. change (fee a d 3+8=12)%nat in L. lia.
      - change (4<=height (a-Z.of_nat (S i)) d+fee a d (S i))%nat.
        specialize (I ltac:(lia));lia. }
    set (v:=(t+fee a d (S (S i))-2)%nat).
    assert (eq:v=(height (a-Z.of_nat (S i)) d+(t+fee a d (S i)-2))%nat).
    { unfold v. rewrite (fee_equation a d (S i)). lia. }
    rewrite <-eq in F. destruct F as [X [Y Z0]].
    assert (Q:forall j,(bits (S v)|(weight k (S i)-weight l (S i))*atC (base a d (S i)) j)).
    { intro j. apply (lower _ (S i+(t-Nat.log2 (S i))+fee a d (S i))%nat).
      - lia.
      - rewrite concat. apply times_dvd;[exact A|apply base_floor]. }
    change (edge v (tag a d (S i)+samples a d i) (jump k l a d (S i))).
    split.
    + intro j. rewrite jump_step. apply Z.divide_add_r;[apply X|apply (lower _ (S v));[lia|apply Q]].
    + split.
      * rewrite jump_step. apply keep_odd;auto.
      * intros j h. rewrite jump_step. apply Z.divide_add_r;auto.
Qed.

Lemma travels k l a d w t (loc:site w a d) (cap:(w<=73)%nat)
    (gt:(0<t)%nat) (q:preciseOrder t (delta k l)) :
    edge (w+137+t) (tag a d 138) (jump k l a d 145).
Proof.
  pose proof (spread _ _ _ _ _ _ 145 loc cap gt q ltac:(lia)) as h.
  change (edge (t+fee a d 146-2) (samples a d 145) (jump k l a d 145)) in h.
  rewrite (first_fee _ _ _ loc),(small_tag _ _ _ loc) in h.
  replace (w+137+t)%nat with (t+(139+w)-2)%nat by lia. exact h.
Qed.
