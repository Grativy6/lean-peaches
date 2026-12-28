From Stdlib Require Import Arith PeanoNat ZArith Lia Bool Ring List.
Require Import PolynomialRows SplitRows ThreeCorners Segment ScaledRows WordScale
               MixedTail SmallWeights RawPrefix ReadingLayer.
Require WordLifts FlatRoster.
Import ListNotations.
Open Scope Z_scope.
Require Import TwoPegs.
(* Twelve closed measurements in total. The natural iteration limit
   is 145 even at the two 76-place words. *)
Lemma measured_even : anchor evenRef 5=true.
Proof. vm_compute. reflexivity. Qed.
Lemma measured_odd : anchor oddRef 1=true.
Proof. vm_compute. reflexivity. Qed.
Lemma right_even_8 : right_test 462 8 154 2=true.
Proof. vm_compute. reflexivity. Qed.
Lemma right_even_9 : right_test 590 9 157 2=true.
Proof. vm_compute. reflexivity. Qed.
Lemma right_even_10 : right_test 4174 10 160 2=true.
Proof. vm_compute. reflexivity. Qed.
Lemma right_even_11 : right_test 2126 11 163 2=true.
Proof. vm_compute. reflexivity. Qed.
Lemma right_even_12 : right_test 92238 12 166 2=true.
Proof. vm_compute. reflexivity. Qed.
Lemma right_even_13 : right_test 256078 13 168 1=true.
Proof. vm_compute. reflexivity. Qed.
Lemma right_even_70 : right_test evenRef 70 283 2=true.
Proof. vm_compute. reflexivity. Qed.
Lemma right_odd_8 : right_test 443 8 154 2=true.
Proof. vm_compute. reflexivity. Qed.
Lemma right_odd_9 : right_test 59 9 156 1=true.
Proof. vm_compute. reflexivity. Qed.
Lemma right_odd_72 : right_test oddRef 72 283 2=true.
Proof. vm_compute. reflexivity. Qed.
