(* A sharp handoff from one scalar inequality to a minimum row length.
   The last integer before a change of bit length certifies necessity. *)
From Stdlib Require Import ZArith Lia.
Require Import WholeNumbers.
Open Scope Z_scope.

Definition edge h := 2^(h-1)-1.
Definition ticket c h := Z.sqrt (c*edge h-1)+1.
Definition sufficient c h k := forall n:Z,0<=n -> k^2<c*n -> h<=bits n.

Lemma edge_pos h (hi:2<=h) : 1<=edge h.
Proof.
  assert (lo:2^1<=2^(h-1)) by (apply Z.pow_le_mono_r;lia).
  unfold edge;lia.
Qed.

Lemma exact_ticket c h k (pos:0<c) (hi:2<=h) (live:0<=k) :
    ticket c h<=k <-> c*edge h<=k^2.
Proof.
  pose proof (edge_pos _ hi).
  pose proof (Z.sqrt_lt_square (c*edge h-1) k ltac:(nia) live).
  unfold ticket. rewrite Z.pow_2_r. lia.
Qed.

Lemma length_iff n h (live:0<=n) (hi:2<=h) :
    h<=bits n <-> edge h<n.
Proof.
  pose proof (edge_pos _ hi).
  destruct (Z.eq_dec n 0) as [->|nz].
  - unfold bits. change (Z.log2 0) with 0;lia.
  - pose proof (Z.log2_le_pow2 n (h-1) ltac:(lia)). unfold edge,bits in *;lia.
Qed.

Theorem exactly c h k (pos:0<c) (hi:2<=h) (live:0<=k) :
    sufficient c h k <-> ticket c h<=k.
Proof.
  rewrite exact_ticket by assumption. split.
  - intro rule. pose proof (edge_pos _ hi).
    destruct (Z_le_gt_dec (c*edge h) (k^2));[assumption|].
    pose proof (proj1 (length_iff (edge h) h ltac:(lia) hi)
      (rule (edge h) ltac:(lia) ltac:(lia))). lia.
  - intros cap n nn wide. apply length_iff;[assumption|assumption|nia].
Qed.

Lemma dyadic h (hi:561<=h) :
    2^(h/2+1)<=ticket 144 h<=2^(h/2+4).
Proof.
  pose proof (Z.div_mod h 2 ltac:(lia)). pose proof (Z.mod_pos_bound h 2 ltac:(lia)).
  assert (p:0<=ticket 144 h) by (unfold ticket;pose proof (Z.sqrt_nonneg (144*edge h-1));lia).
  pose proof (edge_pos h ltac:(lia)) as e.
  split.
  - pose proof (proj1 (exact_ticket 144 h (ticket 144 h) ltac:(lia) ltac:(lia) p) (Z.le_refl _)).
    apply (proj2 (Z.pow_le_mono_l_iff (2^(h/2+1)) (ticket 144 h) 2 ltac:(apply Z.pow_nonneg;lia) p ltac:(lia))).
    rewrite <-Z.pow_mul_r by lia.
    assert (move:2^((h/2+1)*2)<=2^(h-1+3)) by (apply Z.pow_le_mono_r;lia).
    rewrite Z.pow_add_r in move by lia. unfold edge in *;lia.
  - apply (proj2 (exact_ticket 144 h (2^(h/2+4)) ltac:(lia) ltac:(lia) ltac:(apply Z.pow_nonneg;lia))).
    rewrite <-Z.pow_mul_r by lia.
    assert (move:2^(h-1+8)<=2^((h/2+4)*2)) by (apply Z.pow_le_mono_r;lia).
    rewrite Z.pow_add_r in move by lia. unfold edge;lia.
Qed.

Lemma launch k h (hi:561<=h) (big:ticket 144 h<=k) :
    2^279<=k /\ h<=k.
Proof.
  pose proof (proj1 (dyadic h hi)).
  pose proof (Z.div_mod h 2 ltac:(lia)). pose proof (Z.mod_pos_bound h 2 ltac:(lia)).
  pose proof (Z.pow_le_mono_r 2 279 (h/2+1) ltac:(lia) ltac:(lia)).
  pose proof (Z.pow_gt_lin_r 2 (h/2) ltac:(lia) ltac:(lia)).
  rewrite Z.pow_add_r in * by lia. lia.
Qed.
