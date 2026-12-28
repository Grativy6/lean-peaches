(* The binary divisibility of a hit and the size of the auxiliary value. *)
From Stdlib Require Import Arith Lia ZArith.
Require Import PolynomialRows SplitRows PairCut HighFactors SlotHeight SmallPair.
Require RowScale OddArithmetic.
Open Scope Z_scope.

Definition baseCost k := (k+Z.to_nat (fact k))%nat.
Lemma magnitude x : (0<x)%nat ->
    bits (Nat.log2 x)<=Z.of_nat x<bits (S (Nat.log2 x)).
Proof.
  intro X. destruct (Nat.log2_spec _ X) as [L H].
  apply Nat2Z.inj_le in L. apply Nat2Z.inj_lt in H.
  rewrite Nat2Z.inj_pow in L,H. exact (conj L H).
Qed.
Lemma budget_fact k : bits k*fact k <= bits (baseCost k).
Proof.
  unfold baseCost. rewrite concat. apply Z.mul_le_mono_nonneg_l;
    [pose proof (positive k);lia|].
  pose proof (fac_pos k). unfold bits. rewrite Z2Nat.id by lia.
  pose proof (Z.pow_gt_lin_r 2 (fact k) ltac:(lia) ltac:(lia));lia.
Qed.
Lemma bits_order a b : bits a<=bits b -> (a<=b)%nat.
Proof.
  intro H. unfold bits in H. apply Z.pow_le_mono_r_iff in H;lia.
Qed.
Theorem paid k n r : (0<k)%nat -> (2*k<=n)%nat -> RowScale.hit n k ->
   (r+baseCost k<=k*Nat.log2 n)%nat -> (bits r|poly k (Z.of_nat n)).
Proof.
  intros K N [_ [b B]] P.
  assert (V:poly k (Z.of_nat n)=fact k*bits b).
  { rewrite poly_eq,B. unfold OddArithmetic.power. rewrite Nat2Z.inj_pow. reflexivity. }
  assert (U:bits (k*Nat.log2 n)<=bits (baseCost k+b)).
  { destruct (magnitude n ltac:(lia)) as [D Y].
    pose proof (proj1 (bounds k (Z.of_nat n) ltac:(lia))) as A.
    rewrite (Nat.mul_comm k (Nat.log2 n)),<-block_power.
    eapply Z.le_trans.
    - apply (Z.pow_le_mono_l _ (2*(Z.of_nat n-Z.of_nat k))).
      pose proof (positive (Nat.log2 n));lia.
    - rewrite Z.pow_mul_l,concat.
      change (bits k*(Z.of_nat n-Z.of_nat k)^Z.of_nat k <= bits (baseCost k)*bits b).
      apply Z.le_trans with (bits k*poly k (Z.of_nat n)).
      + apply Z.mul_le_mono_nonneg_l;[pose proof (positive k);lia|exact A].
      + rewrite V,Z.mul_assoc. apply Z.mul_le_mono_nonneg_r;
          [pose proof (positive b);lia|apply budget_fact]. }
  apply bits_order in U. rewrite V. apply Z.divide_mul_r,raise_bits;lia.
Qed.

Open Scope nat_scope.
Definition lowerLimit k C H := 29*C+2*(span k+1)+H+1.

Lemma choose_scale k u v : 0<u -> (32+k+1)*(32*u)<=v ->
  exists t,32<=t /\ k+1<=t /\ 32*t*u<=v /\ S v<=33*t*u.
Proof.
  intros U V. set (t:=v/(32*u)). exists t.
  assert (T:32+k+1<=t).
  { apply Nat.div_le_lower_bound;nia. }
  pose proof (Nat.div_mod v (32*u) ltac:(lia)) as E.
  pose proof (Nat.mod_upper_bound v (32*u) ltac:(lia)) as R.
  fold t in E. assert (A:32*u<=t*u) by nia. repeat split;nia.
Qed.
Lemma degree_gap k t m : 3<=k -> 0<t -> S m=32*t ->
   span k*t<k*S m /\ span k*t+span k*t<k*m+(2*t+k+1).
Proof.
  intros K T M. unfold span.
  assert (A:k*m+k=k*(32*t)) by (rewrite <-M;ring).
  split;nia.
Qed.
Lemma large_hit u v a k t C : a+C=k*u -> baseCost k<=C -> 0<t -> 32*t*u<=v ->
   29*t*a+baseCost k<=k*v.
Proof.
  intros A B T V.
  assert (H:32*t*(a+C)=k*(32*t*u)) by (rewrite A;ring).
  eapply Nat.le_trans;[|apply Nat.mul_le_mono_l;exact V]. nia.
Qed.

Lemma strict k u v t H C a : 3<=k -> 0<t -> S v<=33*t*u ->
  lowerLimit k C H<=u -> a+C=k*u ->
  H*t+(span k*t+1)*(u+2)+S v < 29*t*a.
Proof.
  intros K T V B A. unfold lowerLimit in B.
  assert (P:span k+35<=29*k) by (unfold span;lia).
  assert (L:(span k*t+1)*(u+2)<= (span k+1)*t*(u+2)) by
    (apply Nat.mul_le_mono_r;nia).
  pose proof (Nat.mul_le_mono_r _ _ (t*u) P) as Y.
  pose proof (Nat.mul_le_mono_r _ _ t B) as Z0.
  assert (D:29*t*a+29*t*C=29*k*(t*u)).
  { replace (29*t*a+29*t*C) with (29*t*(a+C)) by ring. rewrite A;ring. }
  nia.
Qed.
Lemma lower_value (n:nat) (z:Z) : z<>0%Z -> (bits n|z)%Z -> (bits n<=Z.abs z)%Z.
Proof.
  intros N D. apply Z.divide_pos_le;[now apply Z.abs_pos|].
  now apply Z.divide_abs_r.
Qed.
