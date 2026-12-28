(* Price the complete Pascal row by moving up one row at a time.
   Use the same two leading terms for the saturated boundary. *)
From Stdlib Require Import Arith PeanoNat Lia ZArith.
Require ShortPrice OddArithmetic RowScale.
Open Scope nat_scope.

Lemma first_two x k : x^(S k) + S k*x^k <= (x+1)^S k.
Proof.
  induction k as [|k ih].
  - rewrite !Nat.pow_succ_r';cbn [Nat.pow];nia.
  - eapply Nat.le_trans with (m:=(x^(S k)+S k*x^k)*x + x^(S k)).
    + rewrite Nat.pow_succ_r'. rewrite (Nat.pow_succ_r' x k). nia.
    + assert (up:x^(S k)<=(x+1)^S k) by (apply Nat.pow_le_mono_l;lia).
      pose proof (Nat.mul_le_mono_r _ _ x ih).
      replace ((x+1)^S (S k)) with ((x+1)^S k*(x+1)) by (rewrite (Nat.pow_succ_r' (x+1) (S k));ring).
      nia.
Qed.

Lemma starts k : ShortPrice.fac k*2^k <= (k+1)^k.
Proof.
  induction k as [|k ih];[apply Nat.le_refl|].
  cbn [ShortPrice.fac]. rewrite Nat.pow_succ_r'.
  pose proof (first_two (k+1) k) as bound.
  rewrite (Nat.pow_succ_r' (k+1) k) in bound.
  replace (S k+1) with (k+1+1) by lia. nia.
Qed.

Theorem count k n (fit:k<=n) : ShortPrice.fac k*RowScale.ways n k <= (n+1)^k.
Proof.
  revert k fit. induction n as [|n ih];intros k fit.
  - replace k with O by lia;apply Nat.le_refl.
  - destruct (Nat.eq_dec k (S n)) as [eq|ne].
    + subst k. rewrite RowScale.all. exact (starts (S n)).
    + destruct k as [|j];[apply Nat.le_refl|].
      rewrite RowScale.legal,Nat.mul_add_distr_l,Nat.add_comm.
      replace (S n+1) with (n+1+1) by lia.
      eapply Nat.le_trans;[|apply first_two].
      apply Nat.add_le_mono;[apply ih;lia|].
      cbn [ShortPrice.fac]. rewrite <-Nat.mul_assoc. apply Nat.mul_le_mono_l. apply ih;lia.
Qed.

Theorem charge n k b c u (fit:k<=n) (cost:2^c<ShortPrice.fac k)
    (power:RowScale.ways n k=2^b) (low:n<2^u) : b+c<k*u.
Proof.
  apply (proj2 (Nat.pow_lt_mono_r_iff 2 _ _ ltac:(lia))).
  rewrite Nat.pow_add_r,(Nat.mul_comm k u),Nat.pow_mul_r.
  pose proof (count k n fit) as cap. rewrite power,Nat.add_1_r in cap.
  eapply Nat.lt_le_trans;[|exact (Nat.le_trans _ _ _ cap (Nat.pow_le_mono_l _ _ k low))].
  rewrite Nat.mul_comm. apply Nat.mul_lt_mono_pos_r;[pose proof (Nat.pow_nonzero 2 b ltac:(lia));lia|exact cost].
Qed.
