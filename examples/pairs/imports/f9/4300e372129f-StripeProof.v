From Stdlib Require Import Arith Bool ZArith List.
Require Import StripeCell CleanList ManyRows MeterTable.
Open Scope nat_scope.

Definition allEven := stripeEven ++ smallEven.
Definition allOdd := stripeOdd ++ smallOdd.
Lemma evenChecks : forallb check allEven = true.
Proof. unfold allEven;rewrite forallb_app,stripeEven_ok,smallEven_ok;reflexivity. Qed.
Lemma oddChecks : forallb check allOdd = true.
Proof. unfold allOdd;rewrite forallb_app,stripeOdd_ok,smallOdd_ok;reflexivity. Qed.

(* Binary weight sums are exact. No enumeration through 2^79. *)
Lemma test78 : certificate 78 7 79 11 12 stripeEven=true.
Proof. vm_compute;reflexivity. Qed.
Lemma test59 : certificate 59 7 74 3 4 stripeOdd=true.
Proof. vm_compute;reflexivity. Qed.
Lemma test14 : certificate 14 5 79 47 48 allEven=true.
Proof. vm_compute;reflexivity. Qed.
Lemma test27 : certificate 27 5 74 15 16 allOdd=true.
Proof. vm_compute;reflexivity. Qed.

Theorem four : above 78 7 11 12 /\ above 59 7 3 4 /\
       above 14 5 47 48 /\ above 27 5 15 16.
Proof.
  split;[exact (ordinary _ _ _ _ _ _ stripeEven_ok test78)|].
  split;[exact (ordinary _ _ _ _ _ _ stripeOdd_ok test59)|].
  split;[exact (ordinary _ _ _ _ _ _ evenChecks test14)|
         exact (ordinary _ _ _ _ _ _ oddChecks test27)].
Qed.
