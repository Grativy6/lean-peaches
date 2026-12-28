(* Convert the sum of progressions to a numerical interval guarantee.
   Large literals stay binary. The counted allowances remain natural. *)
From Stdlib Require Import List ZArith Lia Arith.
Require Import PolynomialRows StripeCell CleanList SortEnds AnyStart WholeBook Sibling.
Open Scope Z_scope.

Definition P := 9671406556917033397649408.
Definition A := 61890312227474923184.
Definition D := 1000000000000000000000.
Definition gap := 8185976273242389036924928.
Definition bound := 981793567502572060797448.
Definition round_bound := 1000000000000000000000000.

Definition allowance n z r := Z.of_nat n*M<=P*(Z.of_nat z+r).
Definition victories n z := A*Z.of_nat n<D*Z.of_nat z.
Definition support a n z := exists xs,valid a n xs /\ length xs=z.

Lemma arithmetic :
    P=bits 83 /\ M*D=P*A+gap /\ 0<gap /\
    P*831*D < bound*gap /\ (bound-1)*gap<=P*831*D /\
    P*831*D < round_bound*gap /\ bound<round_bound /\ round_bound<bits 80.
Proof. vm_compute;repeat split;try reflexivity;try easy;discriminate. Qed.

Theorem interval a n :
   exists z,support a n z /\
     Z.of_nat (n/2^83)*M<=Z.of_nat z /\ allowance n z 831.
Proof.
  destruct data as [E [L N]].
  pose proof (distinct_at a n 83 packed 0 (proj1 reduced) E) as V.
  destruct (count_at a n 83 packed 0 E) as [X Y].
  exists (length (list_at a n packed)).
  split;[exists (list_at a n packed);auto|].
  apply Nat2Z.inj_le in X,Y.
  rewrite Nat2Z.inj_mul,total_amount,L in X.
  rewrite !Nat2Z.inj_mul,Nat2Z.inj_add,Nat2Z.inj_pow,total_amount,L,N in Y.
  split;[exact X|]. exact Y.
Qed.
Lemma sufficient n z r : allowance n z r -> P*r*D<Z.of_nat n*gap -> victories n z.
Proof.
  intros H T. unfold allowance in H. unfold victories.
  destruct arithmetic as [_ [E _]].
  assert (P0:0<P) by easy. assert (D0:0<D) by easy.
  apply (proj2 (Z.mul_lt_mono_pos_l P _ _ P0)).
  pose proof (Z.mul_le_mono_nonneg_r _ _ D ltac:(lia) H) as U.
  replace (Z.of_nat n*M*D) with (Z.of_nat n*(M*D)) in U by ring.
  rewrite E in U. unfold gap,P,D,A in U,T|-*. lia.
Qed.
Lemma shift_bound n r b : P*r*D<b*gap -> b<=Z.of_nat n ->
    P*r*D<Z.of_nat n*gap.
Proof.
  intros H N. apply Z.lt_le_trans with (b*gap);[easy|].
  apply Z.mul_le_mono_nonneg_r;[destruct arithmetic as [_ [_ [G _]]];lia|exact N].
Qed.
Lemma large n z : bound<=Z.of_nat n -> allowance n z 831 -> victories n z.
Proof.
  intros B Y. apply (sufficient n z 831 Y).
  apply (shift_bound _ _ _ (proj1 (proj2 (proj2 (proj2 arithmetic)))) B).
Qed.
Theorem from_round_bound a n : round_bound<=Z.of_nat n ->
    exists z,support a n z /\ victories n z.
Proof.
  intro N. destruct (interval a n) as [z [S0 [_ Y]]]. exists z;split;[exact S0|].
  destruct arithmetic as [_ [_ [_ [_ [_ [T _]]]]]]. exact (sufficient _ _ _ Y (shift_bound _ _ _ T N)).
Qed.
Theorem from_bound a n : bound<=Z.of_nat n ->
    exists z,support a n z /\ victories n z.
Proof.
  intro L. destruct (interval a n) as [z [S0 [_ Y]]]. exists z. split;[exact S0|exact (large _ _ L Y)].
Qed.
Theorem ordinary n : (2^149<=n)%nat -> exists z,support O n z /\ victories n z.
Proof.
  intro B. apply from_bound.
  apply Z.le_trans with (Z.of_nat (2^149));[|now apply Nat2Z.inj_le].
  rewrite Nat2Z.inj_pow. vm_compute;easy.
Qed.


Lemma charge_iff n : P*831*D < Z.of_nat n*gap <-> bound<=Z.of_nat n.
Proof. unfold P,D,gap,bound. lia. Qed.
Lemma exact_multiple a t : exists z,support a (t*2^83)%nat z /\ Z.of_nat t*M<=Z.of_nat z.
Proof.
  destruct (interval a (t*2^83)%nat) as [z [H [D0 _]]].
  rewrite Nat.div_mul in D0;[exists z;auto|apply Nat.pow_nonzero;lia].
Qed.
