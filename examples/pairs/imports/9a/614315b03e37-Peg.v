From Stdlib Require Import Arith PeanoNat ZArith Lia Bool Ring List.
Require Import PolynomialRows SplitRows ThreeCorners Segment ScaledRows WordScale
               MixedTail SmallWeights RawPrefix ReadingLayer.
Require WordLifts FlatRoster.
Import ListNotations.
Open Scope Z_scope.
Require Import DiskBudget HeadDegree.
Require ShiftedRow PublicCounter RowScale.

(* The single distinguished multiplier at index two moves by an exact
   order. For the remaining terms the Pascal period gives a lower bound. *)
Definition delta k l := Z.of_nat k-Z.of_nat l.

Lemma pass_price k t x i (pos:(0<i)%nat) (le:(Nat.log2 i<=t)%nat) :
  (bits (t-Nat.log2 i)|Z.of_nat (RowScale.ways (k+x*2^t) i)-Z.of_nat (RowScale.ways k i)).
Proof.
  induction x as [|x ih].
  - rewrite Nat.mul_0_l,Nat.add_0_r,Z.sub_diag. apply Z.divide_0_r.
  - pose proof (ShiftedRow.period_row i (k+x*2^t)%nat (t-Nat.log2 i)%nat pos) as step.
    unfold ShiftedRow.span_at,PublicCounter.unit,PublicCounter.pow in step.
    rewrite !ShiftedRow.read_row,Nat2Z.inj_pow in step.
    replace (Nat.log2 i+(t-Nat.log2 i))%nat with t in step by lia.
    replace (k+S x*2^t)%nat with (k+x*2^t+2^t)%nat by nia.
    change (bits (t-Nat.log2 i) | Z.of_nat (RowScale.ways (k+x*2^t+2^t) i) -
                                    Z.of_nat (RowScale.ways (k+x*2^t) i)) in step.
    destruct ih as [u a],step as [v b]. exists (v+u);nia.
Qed.

Lemma close_prices k l i t (p:(0<i)%nat) (e:(bits t|delta k l)) :
    (bits (t-Nat.log2 i) | Z.of_nat (RowScale.ways k i)-Z.of_nat (RowScale.ways l i)).
Proof.
  destruct (le_dec (Nat.log2 i) t) as [le|lo].
  - apply WordLifts.mod_equal in e.
    assert (same:(k mod 2^t=l mod 2^t)%nat).
    { apply Nat2Z.inj. rewrite !Nat2Z.inj_mod,Nat2Z.inj_pow. exact e. }
    pose proof (Nat.div_mod k (2^t) ltac:(apply Nat.pow_nonzero;lia)) as a.
    pose proof (Nat.div_mod l (2^t) ltac:(apply Nat.pow_nonzero;lia)) as b.
    pose proof (pass_price (l mod 2^t)%nat t (k/2^t)%nat i p le) as top.
    pose proof (pass_price (l mod 2^t)%nat t (l/2^t)%nat i p le) as bot.
    replace (l mod 2^t+k/2^t*2^t)%nat with k in top by nia.
    replace (l mod 2^t+l/2^t*2^t)%nat with l in bot by nia.
    destruct top as [u U],bot as [v V]. exists (u-v);nia.
  - replace (t-Nat.log2 i)%nat with O by lia. apply Z.divide_1_l.
Qed.

Lemma weight_bound k l t i (p:(2<=i)%nat) (e:(bits t|delta k l)) :
    (bits (i+(t-Nat.log2 i))|weight k i-weight l i).
Proof.
  destruct i as [|i];[lia|].
  pose proof (close_prices k l i t ltac:(lia) e) as b.
  pose proof (close_prices k l (S i) t ltac:(lia) e) as a.
  pose proof (Nat.log2_le_mono i (S i) ltac:(lia)).
  apply (lower (t-Nat.log2 (S i))%nat (t-Nat.log2 i)%nat _ ltac:(lia)) in b.
  cbn [RowScale.ways] in a. rewrite !Nat2Z.inj_add in a.
  destruct a as [u A],b as [v B].
  assert (ez:Z.of_nat (FlatRoster.bin k (S i))-Z.of_nat (FlatRoster.bin l (S i))=
     (u-v)*bits (t-Nat.log2 (S i))) by nia.
  unfold weight. rewrite concat. exists (phase (S i)*(u-v)).
  replace (phase (S i)*bits (S i)*Z.of_nat (FlatRoster.bin k (S i))-
           phase (S i)*bits (S i)*Z.of_nat (FlatRoster.bin l (S i))) with
          (phase (S i)*bits (S i)*(Z.of_nat (FlatRoster.bin k (S i))-Z.of_nat (FlatRoster.bin l (S i)))) by ring.
  rewrite ez;ring.
Qed.

Lemma two k : weight k 2=2*Z.of_nat k*(Z.of_nat k-1).
Proof.
  pose proof (f_equal Z.of_nat (RowScale.two_count k)).
  rewrite Nat2Z.inj_add,!Nat2Z.inj_mul in H.
  unfold weight. change (phase 2*bits 2) with 4. change (Z.of_nat 2) with 2 in H. nia.
Qed.

Lemma two_exact k l t (p:(0<t)%nat) (step:preciseOrder t (delta k l)) :
    preciseOrder (S t) (weight k 2-weight l 2).
Proof.
  rewrite !two.
  destruct (lower 1%nat _ _ p (proj1 step)) as [m same].
  change (bits 1) with 2 in same. unfold delta in same.
  destruct (one_step _ _ step) as [j e]. unfold delta in e.
  apply sure. exists (j+(m+Z.of_nat l-1)+2*j*(m+Z.of_nat l-1)).
  rewrite twice.
  replace (2*Z.of_nat k*(Z.of_nat k-1)-2*Z.of_nat l*(Z.of_nat l-1)) with
      (2*(Z.of_nat k-Z.of_nat l)*(Z.of_nat k+Z.of_nat l-1)) by ring.
  rewrite e. replace (Z.of_nat k+Z.of_nat l-1) with (1+2*(m+Z.of_nat l-1)) by lia. ring.
Qed.
