(* The exact arithmetic boundary from the earlier warning-bit basket. *)
From Stdlib Require Import Arith ZArith Lia.
Require Import LiftBits WordRows LocalSamples LiftRoots LocalExclusion.
Require PolynomialRows RowScale OddArithmetic NineLimits.
Open Scope Z_scope.

Lemma bin4 n : val quartic (Z.of_nat n) = 24*Z.of_nat (RowScale.ways n 4).
Proof.
  change 24 with (PolynomialRows.fact 4). rewrite <-PolynomialRows.poly_eq,at4.
  unfold f4. cbv [PolynomialRows.poly PolynomialRows.falling Z.of_nat Pos.of_succ_nat Pos.succ].
  ring.
Qed.
Lemma bin6 n : val sextic (Z.of_nat n) = 720*Z.of_nat (RowScale.ways n 6).
Proof.
  change 720 with (PolynomialRows.fact 6). rewrite <-PolynomialRows.poly_eq,at6.
  unfold f6. cbv [PolynomialRows.poly PolynomialRows.falling Z.of_nat Pos.of_succ_nat Pos.succ].
  ring.
Qed.
Lemma bin8 n : val octic (Z.of_nat n) = 40320*Z.of_nat (RowScale.ways n 8).
Proof.
  change 40320 with (PolynomialRows.fact 8). rewrite <-PolynomialRows.poly_eq,at8.
  unfold f8. cbv [PolynomialRows.poly PolynomialRows.falling Z.of_nat Pos.of_succ_nat Pos.succ].
  ring.
Qed.

Definition highPower (f:list Z) m n high :=
  exists e,high<=e /\ val f n=m*2^e.
Lemma first n (h:NineLimits.high 4 26 n) : highPower quartic 3 (Z.of_nat n) 29.
Proof.
  destruct h as [_ [b [l eq]]]. exists (Z.of_nat b+3). split;[lia|].
  rewrite bin4,eq. unfold OddArithmetic.power. rewrite Nat2Z.inj_pow,Z.pow_add_r by lia.
  change (Z.of_nat 2) with 2. ring.
Qed.
Lemma second n (h:NineLimits.high 6 72 n) : highPower sextic 45 (Z.of_nat n) 76.
Proof.
  destruct h as [_ [b [l eq]]]. exists (Z.of_nat b+4). split;[lia|].
  rewrite bin6,eq. unfold OddArithmetic.power. rewrite Nat2Z.inj_pow,Z.pow_add_r by lia.
  change (Z.of_nat 2) with 2. ring.
Qed.
Lemma third n (h:NineLimits.high 8 101 n) : highPower octic 315 (Z.of_nat n) 108.
Proof.
  destruct h as [_ [b [l eq]]]. exists (Z.of_nat b+7). split;[lia|].
  rewrite bin8,eq. unfold OddArithmetic.power. rewrite Nat2Z.inj_pow,Z.pow_add_r by lia.
  change (Z.of_nat 2) with 2. ring.
Qed.

Lemma depth f m n k (h:highPower f m n k) (pos:0<=k) : (2^k|val f n).
Proof.
  destruct h as [e [l eq]]. rewrite eq. eapply below;[split;[assumption|exact l]|].
  apply Z.divide_factor_r.
Qed.

Theorem four n (h:NineLimits.high 4 26 n) :
    ~repeated 6 (equal4 (Z.of_nat n)).
Proof. apply separate,unique4. exact (depth _ _ _ _ (first n h) ltac:(lia)). Qed.
Theorem six n (h:NineLimits.high 6 72 n) :
    ~repeated 9 (equal6 (Z.of_nat n)).
Proof. apply separate,unique6. exact (depth _ _ _ _ (second n h) ltac:(lia)). Qed.
Theorem eight n (h:NineLimits.high 8 101 n) :
    ~repeated 12 (equal8 (Z.of_nat n)).
Proof. apply separate,unique8. exact (depth _ _ _ _ (third n h) ltac:(lia)). Qed.
