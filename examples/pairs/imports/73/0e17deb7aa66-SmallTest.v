From Stdlib Require Import Arith Lia ZArith List.
Require Import OddArithmetic RowScale ShortPrice SmallBand.
Open Scope nat_scope.
Lemma block_checked : scan 2938 0 (repeat 1%Z 958)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma thirty k n : k<958 -> eligible n k -> visible 30 (ways n k).
Proof.
 intros l e. apply (scan_ok 2938 0 _ (top _) block_checked n k);try rewrite repeat_length;auto;try lia.
 destruct e as [_ [_ le]]. unfold stop,limit in le.
 pose proof (Nat.div_mod (k+14) 18 ltac:(lia)). destruct (k=?1);lia.
Qed.
Lemma small k n : k<958 -> eligible n k -> ~hit n k.
Proof.
 intros h e [_ [b q]]. exact (no_power _ (thirty k n h e) b q).
Qed.

Lemma first_outlier : hit 23 3.
Proof.
 split;[lia|]. exists 11. change (ways 23 3=2048). vm_compute;reflexivity.
Qed.
Lemma one_outlier : hit 7 1.
Proof. split;[lia|]. exists 3. reflexivity. Qed.
