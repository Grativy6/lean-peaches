From Stdlib Require Import List Arith PeanoNat Bool ZArith Lia.
Require Import Tape19 PairScreen Scale17.
Local Open Scope Z_scope.

Definition seen m e x :=
   left (Z.of_nat x) mod m=aim e mod m /\
   right (Z.of_nat x) mod m=side e mod m.
Definition record d := seen (unit 17 d) 72761.
Definition digit n := (n mod 17)%nat.
Lemma fail19 n : ~seen 19 1031 n.
Proof.
  intros [A B]. assert (C:aim 1031 mod 19=15) by (vm_compute;easy).
  assert (D:side 1031 mod 19=13) by (vm_compute;easy).
  rewrite C in A. rewrite D in B.
  destruct (different19 _ A);lia.
Qed.
Lemma first_four d n : (d<=4)%nat -> (record d n <-> pair (unit 17 d) (Z.of_nat n)).
Proof.
  intro D. assert (P:0<unit 17 d) by (apply positive;lia).
  assert (L : (unit 17 d | 83521)) by (apply (down 17 d 4 D)).
  assert (M : forall y z,y mod 83521=z -> y mod unit 17 d=z mod unit 17 d).
  { intros y z <-. apply (proj1 (congr _ _ _ P)).
    exact (Z.divide_trans _ _ _ L (rem 83521 y ltac:(lia))). }
  unfold record,seen,pair. rewrite (M _ _ here).
  assert (U : aim 72761 mod 83521=37585) by (vm_compute;easy).
  rewrite (M _ _ U);easy.
Qed.
Lemma refines d n : record (S d) n -> record d n.
Proof.
  unfold record,seen. intro A.
  assert (L : forall x y,x mod unit 17 (S d)=y mod unit 17 (S d) -> x mod unit 17 d=y mod unit 17 d).
  { intros x y. rewrite <-!congr by (apply positive;lia).
    apply Z.divide_trans. apply down;lia. }
  exact (conj (L _ _ (proj1 A)) (L _ _ (proj2 A))).
Qed.
Local Close Scope Z_scope.
Local Open Scope nat_scope.
Lemma cast n p x : (Z.of_nat n mod Z.of_nat p=Z.of_nat x)%Z <-> n mod p=x.
Proof. rewrite <-Nat2Z.inj_mod,Nat2Z.inj_iff;easy. Qed.
Theorem stage1 n : record 1 n <-> n mod 17=1 \/ n mod 17=9.
Proof.
  rewrite first_four by lia. rewrite (one (Z.of_nat n)).
  rewrite <-(cast n 17 1),<-(cast n 17 9).
  change ((1=Z.of_nat n mod 17 \/ 9=Z.of_nat n mod 17 \/ False) <->
          Z.of_nat n mod 17=1 \/ Z.of_nat n mod 17=9)%Z. intuition congruence.
Qed.
Theorem stage2 n : record 2 n <-> n mod 289=52 \/ n mod 289=43.
Proof.
  rewrite first_four by lia. rewrite (two (Z.of_nat n)).
  rewrite <-(cast n 289 52),<-(cast n 289 43).
  change ((52=Z.of_nat n mod 289 \/ 43=Z.of_nat n mod 289 \/ False) <->
          Z.of_nat n mod 289=52 \/ Z.of_nat n mod 289=43)%Z. intuition congruence.
Qed.
Theorem stage3 n : record 3 n <-> n mod 4913=43.
Proof.
  rewrite first_four by lia. rewrite (three (Z.of_nat n)).
  rewrite <-(cast n 4913 43).
  change ((43=Z.of_nat n mod 4913 \/ False) <->Z.of_nat n mod 4913=43)%Z.
  intuition congruence.
Qed.
Lemma stop n : ~record 4 n.
Proof. rewrite first_four by lia. rewrite (four (Z.of_nat n)). easy. Qed.
