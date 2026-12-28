From Stdlib Require Import List ZArith Arith Bool Lia.
Require Import ResidueRow TurnsScreen LiftLabels LabelProgram AllExponents.
Import ListNotations.
Require Import CutoffSteps JoinPrefix EighteenRows SortedGap.
Local Open Scope nat_scope.
Require Import OddPositions PolynomialRows SplitRows.
Local Open Scope Z_scope.
Require Import Ends16 CrossLists.
Require Import RecordTest.

Lemma below_edge : countAt (edge-1)<=goal.
Proof. apply Z.leb_le;vm_compute;reflexivity. Qed.
Lemma edge_big : 16<edge.
Proof. reflexivity. Qed.
Lemma target_value : goal=bits 4200. Proof. reflexivity. Qed.
Local Opaque goal edge countAt.
Lemma growth n m (le:(n<=m)%nat) : value n<=value m.
Proof. unfold value;apply Nat2Z.inj_le;apply ShortPrice.grows;easy. Qed.
Lemma start n (h:goal<value n) : edge<=Z.of_nat n.
Proof.
  destruct (Z_le_dec edge (Z.of_nat n));[easy|].
  pose proof below_edge as K.
  pose proof (growth n (Z.to_nat (edge-1)) ltac:(lia)) as U.
  rewrite <- (counted (Z.to_nat (edge-1))),Z2Nat.id in U by lia;lia.
Qed.

Lemma larger i j (h:(i<=j)%nat) : bits i<=bits j.
Proof. unfold bits;apply Z.pow_le_mono_r;lia. Qed.
Lemma smaller i j (h:(i<=j)%nat) : roof j<=roof i.
Proof. unfold roof;apply Z.add_le_mono_l,larger;lia. Qed.

Lemma zero_goal d (small:(d<=4200)%nat) : goal mod bits d=0.
Proof.
  apply Z.mod_divide;[apply nonzero|].
  rewrite target_value;exact (raise_bits d 4200 small).
Qed.
Theorem same_question n h d (cap:(d<=4200)%nat) :
   offered 82 n h d <-> reads n h d.
Proof.
  unfold offered,reads,low,zeroAt,bank.
  rewrite (zero_goal d cap), Z.mod_divide by apply nonzero. split.
  - intros [p [_ [u [k [a e]]]]];exact (conj (conj p (conj k e)) (conj u a)).
  - intros [[p [k e]] [u a]]. pose proof (start n k);pose proof edge_big.
    assert (big:(16<n)%nat) by lia. exact (conj p (conj big (conj u (conj k (conj a e))))).
Qed.
Lemma desc d e n (h:(d<=e)%nat) (v:zeroAt n e) : zeroAt n d.
Proof. exact (lower d e _ h v). Qed.
Local Opaque bits checkGap roof bankValue.
Theorem exact_test t (ok:check t=true) d (lo:(fromD t<=d)%nat) (hi:(d<=toD t)%nat) :
    reads (Z.to_nat (row t)) (high t) d /\
    (forall n,low n d -> row t<=Z.of_nat n) /\
    forall h, possible h d <-> (h<=high t)%nat.
Proof.
  unfold check in ok;cbv zeta in ok.
  destruct (proj1 (andb_true_iff _ _) ok) as [t1 gap].
  destruct (proj1 (andb_true_iff _ _) t1) as [t2 tail].
  destruct (proj1 (andb_true_iff _ _) t2) as [t3 A].
  destruct (proj1 (andb_true_iff _ _) t3) as [t4 v].
  destruct (proj1 (andb_true_iff _ _) t4) as [t5 u].
  destruct (proj1 (andb_true_iff _ _) t5) as [t6 gt].
  destruct (proj1 (andb_true_iff _ _) t6) as [t7 pos].
  destruct (proj1 (andb_true_iff _ _) t7) as [t8 H].
  destruct (proj1 (andb_true_iff _ _) t8) as [_ cap].
  clear t1 t2 t3 t4 t5 t6 t7 t8 ok.
  apply Nat.leb_le in cap. apply Nat.ltb_lt in H.
  apply Z.leb_le in pos,v. apply Z.ltb_lt in gt,u. apply Z.eqb_eq in A,tail.
  assert (eq:countAt (row t)=value (Z.to_nat (row t))) by
    (rewrite <-counted,Z2Nat.id by lia;reflexivity).
  rewrite eq in gt,u,v,A,tail.
  assert (L:low (Z.to_nat (row t)) d).
  { split;[apply paid;exact A|split;[exact gt|]].
    apply (desc d (toD t) _ hi). unfold zeroAt.
    apply Z.mod_divide;[apply nonzero|exact tail]. }
  assert (bound:forall n,low n d -> row t<=Z.of_nat n).
  { intros n [fit [tall lowEnd]].
    exact (distance t n fit (start n tall) ltac:(lia) (desc _ _ _ lo lowEnd) gap). }
  split;[exact (conj L (conj (Nat.lt_le_incl _ _ H) u))|split;[exact bound|]].
  intro h;split.
  - intros [n [r [le lt]]].
    destruct (le_dec h (high t));[easy|].
    pose proof (smaller (S (high t)) h ltac:(lia)).
    pose proof (bound _ r).
    pose proof (growth (Z.to_nat (row t)) n ltac:(lia));lia.
  - intro h0;exists (Z.to_nat (row t));split;[exact L|split;[lia|]].
    exact (Z.lt_le_trans _ _ _ u (smaller _ _ h0)).
Qed.
