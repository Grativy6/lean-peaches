From Stdlib Require Import ZArith Arith Lia.
Require Import StepWindow PowerReceipt.
Open Scope Z_scope.
Definition everywhere c := forall k n,model k n -> out k n c.
Definition middle c := forall k n,model k n -> wide k n -> out k n c.
Definition late c := forall k n,model k n -> 2^672<=k -> out k n c.

Lemma before k n (h:k<2^672) : scales k n.
Proof.
  intros s p q. assert (2^672<=2^atCost s) by (apply Z.pow_le_mono_r;unfold atCost;lia). lia.
Qed.

Lemma simple_guard k n (h:model k n) : 0<=n.
Proof. destruct h as [p [b _]]. lia. Qed.

(* Exact scalar countertests. None asserts a binomial hit. *)
Lemma first : model (2^256) (5*2^464).
Proof.
  split;[apply Z.pow_pos_nonneg;lia|].
  split;[vm_compute;reflexivity|]. split;[vm_compute;reflexivity|].
  split.
  - intros [q|q];vm_compute in q;contradiction || (exfalso;apply q;reflexivity).
  - apply before;vm_compute;reflexivity.
Qed.

Lemma second : model (2^513) (2^1019) /\ wide (2^513) (2^1019).
Proof.
  split.
  - split;[apply Z.pow_pos_nonneg;lia|]. split;[vm_compute;reflexivity|].
    split;[vm_compute;reflexivity|]. split;[intro;vm_compute;reflexivity|].
    apply before;vm_compute;reflexivity.
  - right;apply Z.pow_le_mono_r;lia.
Qed.

Lemma third : model (2^672) (2^1344).
Proof.
  split;[apply Z.pow_pos_nonneg;lia|]. split;[vm_compute;reflexivity|].
  split;[vm_compute;reflexivity|]. split;[intro;vm_compute;reflexivity|].
  replace (2^1344) with ((2^0*2^672)^2) by
    (rewrite Z.pow_0_r,Z.mul_1_l,<-Z.pow_mul_r by lia;reflexivity).
  apply admissible;[apply Z.pow_nonneg;lia|lia|].
  apply Z.pow_lt_mono_r;unfold atCost;lia.
Qed.

Lemma not46 : ~out (2^256) (5*2^464) 46.
Proof.
  unfold out. rewrite <-Z.pow_mul_r by lia.
  replace (2^46*(5*2^464)) with (5*(2^46*2^464)) by ring.
  rewrite <-Z.pow_add_r, Z.pow_mul_l,<-Z.pow_mul_r by lia.
  apply Z.le_ngt. eapply Z.le_trans.
  - apply Z.mul_le_mono_nonneg_r with (m:=2^1280).
    + apply Z.pow_nonneg;lia.
    + vm_compute;discriminate.
  - rewrite <-Z.pow_add_r by lia. apply Z.pow_le_mono_r;lia.
Qed.

Lemma not8 : ~out (2^513) (2^1019) 8.
Proof.
  unfold out. rewrite <-Z.pow_add_r,<-!Z.pow_mul_r by lia.
  apply Z.le_ngt,Z.pow_le_mono_r;lia.
Qed.

Lemma not1 : ~out (2^672) (2^1344) 1.
Proof.
  unfold out. rewrite <-Z.pow_add_r,<-!Z.pow_mul_r by lia.
  apply Z.le_ngt,Z.pow_le_mono_r;lia.
Qed.

Theorem global_price c : everywhere c <-> 47<=c.
Proof.
  split.
  - intro all. destruct (Z_le_gt_dec 47 c);[lia|exfalso].
    apply not46. apply (weaker _ _ c);[exact (simple_guard _ _ first)|exact (all _ _ first)|lia].
  - intros h k n m. exact (weaker _ _ _ _ (simple_guard _ _ m) (any _ _ m) h).
Qed.

Theorem wide_price c : middle c <-> 9<=c.
Proof.
  split.
  - intro all. destruct (Z_le_gt_dec 9 c);[lia|exfalso].
    apply not8. destruct second as [m w].
    exact (weaker _ _ _ 8 (simple_guard _ _ m) (all _ _ m w) ltac:(lia)).
  - intros h k n m w. exact (weaker _ _ _ _ (simple_guard _ _ m) (mid _ _ m w) h).
Qed.

Theorem high_price c : late c <-> 2<=c.
Proof.
  split.
  - intro all. destruct (Z_le_gt_dec 2 c);[lia|exfalso].
    apply not1. apply (weaker _ _ c);[exact (simple_guard _ _ third)| |lia].
    exact (all _ _ third (Z.le_refl _)).
  - intros h k n m b. destruct (proj2 (proj2 (proj2 m))) as [_ s].
    exact (weaker _ _ _ _ (simple_guard _ _ m) (high _ _ s b) h).
Qed.
