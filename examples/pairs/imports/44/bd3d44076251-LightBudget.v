From Stdlib Require Import Arith PeanoNat ZArith Lia List Bool.
Require Import OddArithmetic RowScale SmallBand SmallTest.
Open Scope nat_scope.

Fixpoint prefix (r m:nat) :=
  match r with 0=>repeat 1%Z m | S i=>next 0%Z (prefix i m) end.
Lemma correct r m : row r (prefix r m) /\ length (prefix r m)=m.
Proof.
 induction r as [|r [ok size]].
 - split;[apply top|apply repeat_length].
 - cbn [prefix]. split;[apply advance;auto|rewrite next_size;auto].
Qed.

Lemma lookup n k m : k<m ->
   (Z.of_nat (ways n k) mod 2^30)%Z=nth k (prefix n m) 0%Z.
Proof.
 intro h. destruct (correct n m) as [ok len].
 specialize (ok k ltac:(lia)). exact (eq_trans (eq_sym (clipping _)) (eq_sym ok)).
Qed.

Lemma reading :
    (Z.of_nat (ways 1239 503) mod 2^30 = 2^29+2^18)%Z.
Proof.
 rewrite (lookup 1239 503 504 ltac:(lia)).
 vm_compute. reflexivity.
Qed.

Definition reads w :=
  forall k n,2<=k -> k<958 -> 2*k+1<n -> n<=limit k -> visible w (ways n k).

Lemma witness w : w<30 -> ~visible w (ways 1239 503).
Proof.
 intro h. unfold visible.
 assert (d:(2^Z.of_nat w | 2^30)%Z).
 { exists (2^(30-Z.of_nat w))%Z. rewrite <-Z.pow_add_r by lia. f_equal;lia. }
 rewrite <- (Z.mod_mod_divide _ _ _ d),reading.
 assert (u:forallb (fun i=>negb (pass ((2^29+2^18) mod 2^Z.of_nat i)%Z))
                 (seq 0 30)=true) by (vm_compute;reflexivity).
 rewrite forallb_forall in u. specialize (u w ltac:(apply in_seq;lia)).
 apply negb_true_iff in u. congruence.
Qed.
Lemma optimal : reads 30 /\ forall w,reads w -> 30<=w.
Proof.
 split.
 - intros k n l b p h. apply thirty;[assumption|]. unfold eligible,stop.
   rewrite (proj2 (Nat.eqb_neq k 1) ltac:(lia)). lia.
 - intros w h. destruct (le_dec 30 w);[assumption|].
   exfalso. apply (witness w ltac:(lia)). apply (h 503 1239);try lia. unfold limit;lia.
Qed.
