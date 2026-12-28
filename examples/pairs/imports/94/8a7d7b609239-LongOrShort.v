(* Two local polynomial scales. All comparisons with the size of an
   actual row and all deductions from the denominator are made here. *)
From Stdlib Require Import ZArith List Arith Lia.
Require Import CountGate ClaimOnce Hundredths.
Open Scope Z_scope.

Definition family (k:nat) F A :=
   (k=18%nat /\ F=90483 /\ A=9219679) \/
   (k=20%nat /\ F=111455 /\ A=12610807).

Definition options (k:nat) F A m d H r :=
  (m=20 /\ d=13*Z.of_nat k /\ H=F /\ r=1) \/
  (exists t, 3<=t /\ m=32*t /\ d=(16*Z.of_nat k+1)*t /\ H=A*t /\ r=2*t+Z.of_nat k+1).

Definition prefix k :=
  forall n, level n < 262146 -> hit n k -> n=(2*k+1)%nat.
Definition engine k F A :=
  forall x y, (k<x<y)%nat -> 262146<=level x ->
    forall m d H r,options k F A m d H r -> evaluation k x y m d H r.

Lemma paid_range k F A u v (terms:family k F A)
    (large:262146<=u) (first:(Z.of_nat k-1)*u<=v) :
    exists m d H r, options k F A m d H r /\
       bill u v d H<=Z.of_nat k*(v-6) /\
       bill u v d H<=(Z.of_nat k-1)*u*Z.max 0 (m-r).
Proof.
  destruct (Z_lt_ge_dec v (4*Z.of_nat k*u)) as [short|wide].
  - exists 20,(13*Z.of_nat k),F,1. split;[left;auto|].
    unfold bill. destruct terms as [[-> [-> ->]]|[-> [-> ->]]];split;lia.
  - set (t:=v/(21*u)).
    assert (space:21*t*u<=v<21*(t+1)*u).
    { unfold t. pose proof (Z.div_mod v (21*u) ltac:(lia)).
      pose proof (Z.mod_pos_bound v (21*u) ltac:(lia)). nia. }
    assert (pt:3<=t).
    { destruct (Z_le_gt_dec 3 t);[assumption|].
      assert (low:72*u<=v) by (destruct terms as [[-> _]|[-> _]];lia).
      nia. }
    assert (up:v<28*t*u) by nia.
    exists (32*t),((16*Z.of_nat k+1)*t),(A*t),(2*t+Z.of_nat k+1).
    split;[right;exists t;auto|].
    assert (limit:23*t<=Z.max 0 (32*t-(2*t+Z.of_nat k+1))) by
      (destruct terms as [[-> _]|[-> _]];lia).
    split.
    + unfold bill. destruct terms as [[-> [-> ->]]|[-> [-> ->]]];nia.
    + eapply Z.le_trans;[|apply Z.mul_le_mono_nonneg_l;[|exact limit]].
      * unfold bill. destruct terms as [[-> [-> ->]]|[-> [-> ->]]];nia.
      * destruct terms as [[-> _]|[-> _]];lia.
Qed.

Lemma heavy k F A x (terms:family k F A)
    (large:262146<=level x) (hx:hit x k) :
    paid k x (Z.of_nat k*(level x-6)).
Proof.
  destruct (hit_size _ _ hx) as [gt [b [_ [power ok]]]].
  assert (low:(k<=2^5)%nat) by (destruct terms as [[-> _]|[-> _]];cbn;lia).
  pose proof (has_size 5 k x b power low ltac:(unfold level in large;lia) ltac:(lia)).
  eapply paid_less;[|exact ok]. unfold level in *;nia.
Qed.

Theorem exclude k F A x y (terms:family k F A) (boxes:engine k F A)
    (ord:(x<y)%nat) (hx:hit x k) (hy:hit y k) (large:262146<=level x)
    (near:(2^((Z.of_nat k-1)*level x)|Z.of_nat y-Z.of_nat x)) : False.
Proof.
  pose proof (jump x y _ ord near) as first.
  destruct (paid_range _ _ _ _ _ terms large first) as [m [d [H [r [offer [low high]]]]]].
  assert (late:262146<=level y) by (destruct terms as [[-> _]|[-> _]];lia).
  assert (good:(k<x<y)%nat) by (split;[exact (proj1 hx)|exact ord]).
  eapply impossible;[exact (boxes x y good large m d H r offer)| |exact near|
    exact (heavy k F A y terms late hy)|exact low|exact high].
  destruct terms as [[-> _]|[-> _]];lia.
Qed.
