From Stdlib Require Import Arith ZArith Lia Bool.
Require Import StepWindow.
Require Metered.
Open Scope Z_scope.

Definition wide k n := 2^511<=n \/ 2^279<=k.
Definition model k n := 0<k /\ 3*(k+1)<n /\ k^2<58905625000000*n /\
    (wide k n->k^2<144*n) /\ scales k n.
Definition out k n c := k^1025<(2^c*n)^512.
Definition stepData := forall k n,Metered.other k n->scales (Z.of_nat k) (Z.of_nat n).

Lemma actual (data:Metered.Counts) (steps:stepData) k n (late:Metered.other k n) :
    model (Z.of_nat k) (Z.of_nat n).
Proof.
  split;[destruct late as [p _];lia|split;[apply Metered.past;assumption|]].
  split;[exact (Metered.general data k n late)|].
  split;[exact (Metered.improved data k n late)|apply steps;assumption].
Qed.

Lemma weaker k n a c (p:0<=n) (h:out k n a) (le:a<=c) : out k n c.
Proof.
  unfold out in *. eapply Z.lt_le_trans;[exact h|]. apply Z.pow_le_mono_l. split.
  - apply Z.mul_nonneg_nonneg;[apply Z.pow_nonneg|];lia.
  - apply Z.mul_le_mono_nonneg_r;[auto|apply Z.pow_le_mono_r;lia].
Qed.

Lemma small k n p L c (kp:0<k) (lo:k<2^p) (t:k^2<=L*n)
    (limit:2^p*L^512<=(2^c)^512) : out k n c.
Proof.
  unfold out. rewrite split_power.
  replace (k^1024) with ((k^2)^512) by (rewrite <-Z.pow_mul_r by lia;reflexivity).
  eapply Z.lt_le_trans.
  - exact (proj1 (Z.mul_lt_mono_pos_r _ _ _
      (Z.pow_pos_nonneg (k^2) 512 ltac:(nia) ltac:(lia))) lo).
  - apply Z.le_trans with (m:=2^p*(L*n)^512).
    + apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;lia|].
      apply Z.pow_le_mono_l;split;[apply square_pos|auto].
    + rewrite Z.pow_mul_l,Z.pow_mul_l,Z.mul_assoc.
      apply Z.mul_le_mono_nonneg_r;[apply Z.pow_even_nonneg;exists 256;reflexivity|exact limit].
Qed.

Lemma discount k n s c (h:scales k n) (s0:0<=s) (c0:0<=c)
    (start:2^atCost s<=k) (limit:84*(s+9)<=512*c+1024*s) :
    out k n c.
Proof.
  destruct (bracket k s s0 start) as [t [small [lo top]]].
  assert (p:0<k) by (apply Z.lt_le_trans with (m:=2^atCost s);[apply Z.pow_pos_nonneg;unfold atCost;lia|assumption]).
  assert (fit:k<2^(512*c+1024*t)).
  { eapply Z.lt_le_trans;[exact top|]. apply Z.pow_le_mono_r;unfold atCost;lia. }
  unfold out. rewrite split_power.
  eapply Z.lt_le_trans.
  - exact (proj1 (Z.mul_lt_mono_pos_r _ _ _ (Z.pow_pos_nonneg k 1024 p ltac:(lia))) fit).
  - apply Z.le_trans with (m:=(2^c*(2^t*k)^2)^512).
    + rewrite Z.pow_mul_l,step_price,<-Z.pow_mul_r,Z.pow_add_r by lia.
      rewrite (Z.mul_comm c 512),Z.mul_assoc. apply Z.le_refl.
    + pose proof (h t ltac:(lia) lo) as lower.
      apply Z.pow_le_mono_l. split.
      * apply Z.mul_nonneg_nonneg;[apply Z.pow_nonneg;lia|apply square_pos].
      * apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;lia|assumption].
Qed.

Theorem high k n (h:scales k n) (big:2^672<=k) : out k n 2.
Proof. exact (discount _ _ 0 2 h ltac:(lia) ltac:(lia) big ltac:(lia)). Qed.
Theorem higher k n (h:scales k n) (big:2^756<=k) : out k n 0.
Proof. exact (discount _ _ 1 0 h ltac:(lia) ltac:(lia) big ltac:(lia)). Qed.

Lemma mid_cost : 2^672*144^512<=(2^9)^512.
Proof. vm_compute;discriminate. Qed.
Lemma early_cost : 2^279*58905625000000^512<=(2^47)^512.
Proof.
  apply Z.le_trans with (m:=2^279*(2^46)^512).
  - apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;lia|apply Z.pow_le_mono_l;lia].
  - rewrite <-!Z.pow_mul_r,<-Z.pow_add_r by lia. apply Z.pow_le_mono_r;lia.
Qed.

Theorem mid k n (h:model k n) (w:wide k n) : out k n 9.
Proof.
  destruct h as [p [l [_ [test d]]]].
  destruct (Z_lt_ge_dec k (2^672)) as [lo|ge].
  - exact (small _ _ 672 _ 9 p lo (Z.lt_le_incl _ _ (test w)) mid_cost).
  - exact (weaker k n 2 9 ltac:(lia) (high k n d ltac:(lia)) ltac:(lia)).
Qed.

Theorem any k n (h:model k n) : out k n 47.
Proof.
  destruct h as [p [l [bound [test d]]]].
  destruct (Z_lt_ge_dec k (2^279)) as [lo|ge].
  - exact (small _ _ 279 _ 47 p lo (Z.lt_le_incl _ _ bound) early_cost).
  - apply (weaker k n 9 47 ltac:(lia));[apply mid;[unfold model;auto|right;lia]|lia].
Qed.
