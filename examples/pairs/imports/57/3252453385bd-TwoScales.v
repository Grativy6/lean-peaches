(* First and second passes through the outer binomial coefficient. *)
From Stdlib Require Import Arith PeanoNat ZArith Lia.
Require Import WholeNumbers StretchAgain.
Open Scope Z_scope.

Lemma cover i (pos:16<=i) : 224*(32*i+31)<=2^(i+2).
Proof.
  remember (Z.to_nat (i-16)) as j.
  assert (eq:i=16+Z.of_nat j) by lia.
  rewrite eq;clear eq pos Heqj i.
  induction j as [|j ih].
  - vm_compute;discriminate.
  - rewrite Nat2Z.inj_succ. replace (16+Z.succ (Z.of_nat j)+2) with (16+Z.of_nat j+2+1) by lia.
    rewrite Z.pow_add_r by lia. lia.
Qed.

Lemma first_ratio n k (long:2^511<=n) (live:0<=k)
    (limit:k<=56*(bits n*radius n)) :
    2^(29*bits n/64+3)*k<=n.
Proof.
  destruct (lot _ long) as [large [lo [part [size near]]]].
  set (i:=bits n/32). set (t:=29*bits n/64+3).
  assert (step:224*bits n<=2^(i+2)).
  { pose proof (Z.div_mod (bits n) 32 ltac:(lia)).
    pose proof (Z.mod_pos_bound (bits n) 32 ltac:(lia)).
    assert (pos:16<=i) by (unfold i;lia).
    pose proof (cover i pos). unfold i in *;lia. }
  assert (spare:0<=t /\ 0<=i /\ (t+(i+2))*2<=Z.log2 n).
  { unfold i,t. pose proof (Z.div_mod (bits n) 32 ltac:(lia)).
    pose proof (Z.mod_pos_bound (bits n) 32 ltac:(lia)).
    pose proof (Z.div_mod (29*bits n) 64 ltac:(lia)).
    pose proof (Z.mod_pos_bound (29*bits n) 64 ltac:(lia)).
    unfold bits in *;lia. }
  assert (enter:2^(t+(i+2))<=radius n).
  { apply (proj2 (Z.pow_le_mono_l_iff _ (radius n) 2 (Z.pow_nonneg 2 (t+(i+2)) ltac:(lia))
              ltac:(unfold radius;lia) ltac:(lia))).
    rewrite <-Z.pow_mul_r by lia. rewrite Z.pow_2_r.
    eapply Z.le_trans;[apply Z.pow_le_mono_r;[lia|exact (proj2 (proj2 spare))]|].
    pose proof (Z.log2_spec n ltac:(lia)). lia. }
  rewrite Z.pow_add_r in enter by lia.
  assert (pos:0<=2^t) by (apply Z.pow_nonneg;lia).
  pose proof (Z.mul_le_mono_nonneg_l _ _ _ pos step).
  pose proof (Z.mul_le_mono_nonneg_l _ _ _ pos limit).
  assert (h:2^t*(224*bits n)<=radius n) by lia.
  pose proof (Z.mul_le_mono_nonneg_r _ _ (radius n) ltac:(unfold radius;lia) h).
  nia.
Qed.

Lemma first_pass k n a (long:2^511<=Z.of_nat n) (big:(20<=k)%nat)
    (cap:Z.of_nat k<=56*(bits (Z.of_nat n)*radius (Z.of_nat n))) (free:0<=a)
    (upper:bound n k a) (bill:8*a<=19*Z.of_nat k+56*(bits (Z.of_nat n)*radius (Z.of_nat n))) :
    first (Z.of_nat k) (Z.of_nat n).
Proof.
  set (N:=Z.of_nat n) in *. set (K:=Z.of_nat k) in *.
  assert (len:512<=bits N) by (pose proof (lot _ long);tauto).
  set (t:=29*bits N/64+3).
  assert (pay:2<=t /\ 231*bits N+1217<=512*t).
  { pose proof (Z.div_mod (29*bits N) 64 ltac:(lia)).
    pose proof (Z.mod_pos_bound (29*bits N) 64 ltac:(lia)). unfold t;lia. }
  assert (pl:0<K) by (unfold K;lia).
  pose proof (floor_bound k n t a free big (proj1 pay) (first_ratio N K long ltac:(lia) cap) upper) as low.
  fold K in low. unfold first.
  pose proof (Z.mul_le_mono_nonneg_r _ _ K ltac:(lia) (proj2 pay)).
  destruct (Z_lt_ge_dec (33*K) (512*radius N)) as [good|bad];[assumption|exfalso].
  assert (more:bits N*(512*radius N)<=bits N*(33*K)) by (apply Z.mul_le_mono_nonneg_l;lia).
  nia.
Qed.

Lemma second_ratio n k (long:2^511<=n) (live:0<=k)
    (low:k^2<241*n) : 2^((bits n-9)/2)*k<=n.
Proof.
  pose proof (proj1 (proj2 (lot _ long))) as len.
  set (t:=(bits n-9)/2).
  assert (scale:0<=t /\ t*2+8<=Z.log2 n).
  { pose proof (Z.div_mod (bits n-9) 2 ltac:(lia)).
    pose proof (Z.mod_pos_bound (bits n-9) 2 ltac:(lia)).
    unfold t,bits in *;lia. }
  pose proof (Z.log2_spec n ltac:(lia)) as [small _].
  pose proof (Z.pow_le_mono_r 2 _ _ ltac:(lia) (proj2 scale)) as move.
  rewrite Z.pow_add_r,Z.pow_mul_r in move by lia.
  assert (tall:(2^t)^2*241<=n) by nia.
  apply (proj2 (Z.pow_le_mono_l_iff _ n 2
    (Z.mul_nonneg_nonneg _ _ (Z.pow_nonneg 2 t ltac:(lia)) live) ltac:(lia) ltac:(lia))).
  rewrite Z.pow_mul_l. pose proof (Z.mul_le_mono_nonneg_r _ _ n ltac:(lia) tall).
  pose proof (Z.mul_le_mono_nonneg_l _ _ ((2^t)^2) ltac:(nia) (Z.lt_le_incl _ _ low)).
  nia.
Qed.

Lemma second_pass k n a (long:2^511<=Z.of_nat n) (big:(20<=k)%nat)
    (step:(Z.of_nat k)^2<241*Z.of_nat n) (free:0<=a) (upper:bound n k a)
    (bill:200*a<=475*Z.of_nat k+1168*(bits (Z.of_nat n)*radius (Z.of_nat n))) :
    second (Z.of_nat k) (Z.of_nat n).
Proof.
  set (N:=Z.of_nat n) in *. set (K:=Z.of_nat k) in *.
  pose proof (proj1 (proj2 (lot _ long))) as len.
  set (t:=(bits N-9)/2).
  pose proof (Z.div_mod (bits N-9) 2 ltac:(lia)).
  pose proof (Z.mod_pos_bound (bits N-9) 2 ltac:(lia)).
  assert (scale:2<=t /\ bits N<=2*(t+1)+8) by (unfold t;lia).
  assert (pl:0<=K) by (unfold K;lia).
  pose proof (floor_bound k n t a free big (proj1 scale) (second_ratio N K long pl step) upper).
  pose proof (Z.mul_le_mono_nonneg_r _ _ K pl (proj2 scale)).
  unfold second, K in *. nia.
Qed.
