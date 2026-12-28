From Stdlib Require Import ZArith Lia Bool.
Open Scope Z_scope.

Definition atCost (s:Z) := 84*(s+8).
Definition scales k n :=
  forall s:Z,0<=s -> 2^atCost s<=k -> (2^s*k)^2<=n.
Definition passes k n t := t^512*k^1025<n^512.
Definition protects k t := forall n:Z,0<=n->scales k n->passes k n t.
Definition enough k s t := t^512*k<2^(1024*s).
Definition report k := (2^924<=k /\ 17^512*k<2^3072) \/ 2^1008<=k.

Lemma bracket k s (small:0<=s) (lo:2^atCost s<=k) :
    exists r,s<=r /\ 2^atCost r<=k /\ k<2^atCost (r+1).
Proof.
  assert (p:0<k) by (pose proof (Z.pow_pos_nonneg 2 (atCost s)
    ltac:(lia) ltac:(unfold atCost;lia));lia).
  apply (proj1 (Z.log2_le_pow2 _ _ p)) in lo.
  exists (Z.log2 k/84-8).
  pose proof (Z.div_mod (Z.log2 k) 84 ltac:(lia)).
  pose proof (Z.mod_pos_bound (Z.log2 k) 84 ltac:(lia)).
  rewrite (Z.log2_le_pow2 _ _ p),(Z.log2_lt_pow2 _ _ p).
  unfold atCost in *;lia.
Qed.

Lemma step_price k s (p:0<=s) :
    ((2^s*k)^2)^512=2^(1024*s)*k^1024.
Proof.
  rewrite <-Z.pow_mul_r by lia. change (2*512) with 1024.
  rewrite Z.pow_mul_l,<-Z.pow_mul_r by lia. rewrite (Z.mul_comm s 1024). reflexivity.
Qed.

Lemma split_power k : k^1025=k*k^1024.
Proof. change 1025 with (Z.succ 1024). apply Z.pow_succ_r;lia. Qed.

Lemma test k s t (p:0<k) (r:0<=s) :
    passes k ((2^s*k)^2) t <-> enough k s t.
Proof.
  unfold passes,enough. rewrite step_price,split_power,Z.mul_assoc by lia.
  symmetry;apply Z.mul_lt_mono_pos_r,Z.pow_pos_nonneg;lia.
Qed.

Lemma admissible k s (p:0<=k) (r:0<=s) (lt:k<2^atCost (s+1)) :
    scales k ((2^s*k)^2).
Proof.
  intros j pos go.
  assert (a:atCost j<atCost (s+1)).
  { destruct (Z_lt_ge_dec (atCost j) (atCost (s+1)));[assumption|].
    pose proof (Z.pow_le_mono_r 2 (atCost (s+1)) (atCost j) ltac:(lia) ltac:(lia)). lia. }
  assert (j<=s) by (unfold atCost in a;lia).
  apply Z.pow_le_mono_l. split.
  - apply Z.mul_nonneg_nonneg;[apply Z.pow_nonneg|];lia.
  - apply Z.mul_le_mono_nonneg_r;[assumption|apply Z.pow_le_mono_r;lia].
Qed.

Lemma square_pos x : 0<=x^2.
Proof. nia. Qed.

Lemma succeeds k s t (r:0<=s) (lo:2^atCost s<=k) (fit:enough k s t) :
    protects k t.
Proof.
  intros n p use. pose proof (Z.pow_pos_nonneg 2 (atCost s)
    ltac:(lia) ltac:(unfold atCost;lia)).
  pose proof (proj2 (test k s t ltac:(lia) r) fit) as bound.
  eapply Z.lt_le_trans;[exact bound|].
  apply Z.pow_le_mono_l;split;[apply square_pos|apply use;assumption].
Qed.

Lemma permanently k (h:2^1008<=k) : protects k 17.
Proof.
  change (2^atCost 4<=k) in h.
  destruct (bracket k 4 ltac:(lia) h) as [s [ge [ok top]]].
  apply (succeeds k s 17 ltac:(lia) ok).
  unfold enough. eapply Z.lt_le_trans.
  - apply (proj1 (Z.mul_lt_mono_pos_l (17^512) _ _ ltac:(apply Z.pow_pos_nonneg;lia)) top).
  - eapply Z.le_trans.
    + apply Z.mul_le_mono_nonneg_r with (m:=2^2560).
      * apply Z.pow_nonneg;lia.
      * vm_compute;discriminate.
    + rewrite <-Z.pow_add_r by (unfold atCost;lia).
      apply Z.pow_le_mono_r;unfold atCost;lia.
Qed.

Lemma too_soon k (p:0<=k) (h:protects k 17) : 2^924<=k.
Proof.
  destruct (Z_lt_ge_dec k (2^924)) as [lo|ge];[|lia].
  pose proof (h _ (square_pos (2^2*k)) (admissible k 2 p ltac:(lia) lo)) as yes.
  destruct (Z.eq_dec k 0) as [->|pos];[vm_compute in yes;discriminate|].
  apply (proj1 (test k 2 17 ltac:(lia) ltac:(lia))) in yes.
  assert (base:2^(1024*2)<=17^512) by (vm_compute;discriminate).
  assert (more:17^512<=17^512*k) by
    (apply (proj1 (Z.le_mul_diag_r _ _ (Z.pow_pos_nonneg 17 512 ltac:(lia) ltac:(lia))));lia).
  exfalso. exact (Z.lt_irrefl _ (Z.lt_le_trans _ _ _ yes (Z.le_trans _ _ _ base more))).
Qed.

Theorem seventeen k (p:0<=k) : protects k 17 <-> report k.
Proof.
  split.
  - intro h. destruct (Z_lt_ge_dec k (2^1008)) as [lt|ge];[|right;lia].
    pose proof (too_soon k p h) as lo.
    left. split;[assumption|].
    assert (yes:=h _ (square_pos (2^3*k)) (admissible k 3 p ltac:(lia) lt)).
    apply (proj1 (test k 3 17 ltac:(lia) ltac:(lia))). exact yes.
  - intros [[big fit]|p0];[exact (succeeds k 3 17 ltac:(lia) big fit)|apply permanently;auto].
Qed.

Theorem dyadic e (p:0<=e) :
    protects (2^e) 17 <-> (924<=e /\ e<=979) \/ 1008<=e.
Proof.
  rewrite seventeen by (apply Z.pow_nonneg;lia).
  unfold report.
  rewrite <-(Z.pow_le_mono_r_iff 2 924 e ltac:(lia) p),
          <-(Z.pow_le_mono_r_iff 2 1008 e ltac:(lia) p).
  assert (cut:17^512*2^e<2^3072 <-> e<=979).
  { split.
    - intro z. destruct (Z_le_gt_dec e 979);[lia|exfalso].
      apply (Z.lt_irrefl (17^512*2^e)).
      eapply Z.lt_le_trans;[exact z|].
      eapply Z.le_trans with (m:=17^512*2^980);[vm_compute;discriminate|].
      apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;lia|apply Z.pow_le_mono_r;lia].
    - intro h. apply Z.le_lt_trans with (m:=17^512*2^979).
      + apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;lia|apply Z.pow_le_mono_r;lia].
      + vm_compute;reflexivity. }
  rewrite cut. reflexivity.
Qed.

Definition permanent e := forall k:Z,2^e<=k -> protects k 17.
Theorem threshold e (p:0<=e) : permanent e <-> 1008<=e.
Proof.
  split.
  - intro h. destruct (Z_le_gt_dec 1008 e);[assumption|].
    pose proof (proj1 (dyadic 1007 ltac:(lia))
      (h (2^1007) (Z.pow_le_mono_r 2 e 1007 ltac:(lia) ltac:(lia)))) as s. lia.
  - intros high k lo. apply permanently.
    exact (Z.le_trans _ _ _ (Z.pow_le_mono_r 2 _ _ ltac:(lia) high) lo).
Qed.
