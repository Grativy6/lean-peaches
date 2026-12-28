(* Room A's signed cost tested for an arbitrary starting point. *)
From Stdlib Require Import ZArith Arith Lia.
Require Import StepWindow PowerReceipt.
Open Scope Z_scope.

Definition wins u v k n := 2^(512*u)*k^1025 < (2^v*n)^512.
Definition safe e u v := forall k n,2^e<=k -> model k n -> wins u v k n.

Lemma step u v k s (uk:0<=u) (vk:0<=v) (sk:0<=s) (p:0<k) :
   wins u v k ((2^s*k)^2) <-> 2^(512*u)*k<2^(512*v+1024*s).
Proof.
  unfold wins. rewrite Z.pow_mul_l,step_price,split_power by lia.
  rewrite <-Z.pow_mul_r,Z.pow_add_r,(Z.mul_comm v 512),!Z.mul_assoc by lia.
  symmetry;apply Z.mul_lt_mono_pos_r,Z.pow_pos_nonneg;lia.
Qed.

Lemma attains k s (sk:0<=s) (lo:2^atCost s<=k) (hi:k<2^atCost (s+1)) :
   model k ((2^s*k)^2).
Proof.
  assert (p:4<=k) by (apply Z.le_trans with (m:=2^atCost s);
     [change (2^2<=2^atCost s);apply Z.pow_le_mono_r;unfold atCost;lia|auto]).
  assert (k<=2^s*k).
  { replace k with (2^0*k) at 1 by ring.
    apply Z.mul_le_mono_nonneg_r;[lia|apply Z.pow_le_mono_r;lia]. }
  assert (k^2<=(2^s*k)^2) by (apply Z.pow_le_mono_l;lia).
  split;[lia|split;[nia|split;[nia|]]].
  split;[intro;nia|apply admissible;lia].
Qed.

Theorem optimal e s u v (sk:0<=s) (uk:0<=u) (vk:0<=v)
    (lo:atCost s<=e) (hi:e<atCost (s+1)) :
    safe e u v <-> 512*u+atCost (s+1)<=512*v+1024*s.
Proof.
  assert (cost:0<=atCost s) by (unfold atCost;lia).
  split.
  - intro good. set (x:=atCost (s+1)-1).
    assert (ep:e<=x) by (unfold x;lia).
    assert (px:0<2^x) by (apply Z.pow_pos_nonneg;lia).
    pose proof (attains (2^x) s sk
       (Z.pow_le_mono_r 2 (atCost s) x ltac:(lia) ltac:(lia))
       (Z.pow_lt_mono_r 2 x (atCost (s+1)) ltac:(lia) ltac:(lia) ltac:(unfold x;lia))) as witness.
    pose proof (good _ _ (Z.pow_le_mono_r 2 _ _ ltac:(lia) ep) witness) as use.
    apply (proj1 (step u v _ _ uk vk sk px)) in use.
    rewrite <-Z.pow_add_r in use by lia.
    apply (proj2 (Z.pow_lt_mono_r_iff 2 (512*u+x) (512*v+1024*s) ltac:(lia) ltac:(lia))) in use.
    unfold x in *. lia.
  - intros paid k n ge h.
    destruct (bracket k s sk (Z.le_trans _ _ _
      (Z.pow_le_mono_r 2 _ _ ltac:(lia) lo) ge)) as [t [st [openAt top]]].
    destruct h as [pos [_ [_ [_ stairs]]]].
    assert (A:wins u v k ((2^t*k)^2)).
    { apply (proj2 (step _ _ _ t uk vk ltac:(lia) pos)).
      eapply Z.lt_le_trans.
      - apply (proj1 (Z.mul_lt_mono_pos_l _ _ _
          (Z.pow_pos_nonneg 2 (512*u) ltac:(lia) ltac:(lia))) top).
      - rewrite <-Z.pow_add_r by (unfold atCost;lia).
        apply Z.pow_le_mono_r;unfold atCost in *;lia. }
    unfold wins in *. eapply Z.lt_le_trans;[exact A|].
    apply Z.pow_le_mono_l;split.
    + apply Z.mul_nonneg_nonneg;[apply Z.pow_nonneg;lia|apply square_pos].
    + apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;clear;lia|exact (stairs t (Z.le_trans _ _ _ sk st) openAt)].
Qed.

Theorem room_a u (p:0<=u) : safe 8192 u 0 <-> u<=161.
Proof.
  rewrite (optimal 8192 89 u 0 ltac:(lia) p ltac:(lia) ltac:(unfold atCost;lia)
     ltac:(unfold atCost;lia)).
  unfold atCost. lia.
Qed.


Lemma within e s (p:0<=s) (lo:atCost s<=e) (hi:e<atCost (s+1)) :
    model (2^e) ((2^s*2^e)^2).
Proof.
  apply attains;[assumption|apply Z.pow_le_mono_r;lia|].
  apply Z.pow_lt_mono_r;unfold atCost in *;lia.
Qed.

Lemma exact_step e u s (p:0<=s) (q:0<=e) (b:0<=u) (eq:512*u+e=1024*s) :
     2^(512*u)*(2^e)^1025=((2^s*2^e)^2)^512.
Proof.
  rewrite step_price,split_power,Z.mul_assoc by lia.
  rewrite <-Z.pow_add_r,eq by lia. reflexivity.
Qed.

Theorem equality :
    let k:=2^8192 in let n:=(2^89*k)^2 in model k n /\ 2^(512*162)*k^1025=n^512.
Proof.
  intros k n. split.
  all:unfold n,k;clear n k.
  - exact (within 8192 89 ltac:(lia) ltac:(unfold atCost;lia) ltac:(unfold atCost;lia)).
  - exact (exact_step 8192 162 89 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
Qed.
