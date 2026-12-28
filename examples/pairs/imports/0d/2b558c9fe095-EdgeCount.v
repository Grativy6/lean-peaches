(* Reversing a shift of an integer square root is exact even if
   the scaled square happens to be a perfect square. *)
From Stdlib Require Import List ZArith Lia Arith.
Require Import ReadShort RowTapes BothSides OldAddress SameThree Offsets.
Require RowScale OddArithmetic.
Open Scope Z_scope.

Lemma scaled_floor a d (pa:0<=a) (pd:0<d) :
    Z.sqrt (a*d^2)/d=Z.sqrt a.
Proof.
  pose proof (Z.sqrt_spec a pa) as top.
  pose proof (Z.sqrt_spec (a*d^2) ltac:(nia)) as both.
  cbn zeta in *. unfold Z.succ in *.
  set (w:=Z.sqrt a) in *. set (v:=Z.sqrt (a*d^2)) in *.
  assert (pw:0<=w) by (apply Z.sqrt_nonneg).
  assert (pv:0<=v) by (apply Z.sqrt_nonneg).
  assert (lo:d*w<=v).
  { pose proof (Z.mul_le_mono_nonneg_l _ _ (d^2) ltac:(nia) (proj1 top)) as small.
    assert (le:(d*w)^2<(v+1)^2) by nia.
    apply (proj2 (Z.pow_lt_mono_l_iff (d*w) (v+1) 2 ltac:(nia) ltac:(nia) ltac:(lia))) in le;lia. }
  assert (hi:v<d*(w+1)).
  { pose proof (proj1 (Z.mul_lt_mono_pos_l (d^2) _ _ ltac:(nia)) (proj2 top)) as big.
    apply (proj2 (Z.pow_lt_mono_l_iff v (d*(w+1)) 2 pv ltac:(nia) ltac:(lia)));nia. }
  apply Z.le_antisymm.
  - pose proof (Z.div_lt_upper_bound _ _ _ pd hi);lia.
  - apply Z.div_le_lower_bound;assumption.
Qed.

Theorem drop j t i (pt:0<=t) (pi:0<=i) :
    root j (t+i)/2^i=root j t.
Proof.
  unfold root. rewrite Z.pow_add_r,Z.pow_mul_l,Z.mul_assoc by lia.
  apply scaled_floor.
  - apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg;[unfold base;lia|apply Z.pow_nonneg;lia]|apply Z.pow_nonneg;lia].
  - apply Z.pow_pos_nonneg;lia.
Qed.

Theorem parity j s (pj:0<=j) (ps:0<=s) :
    root (j+2*s) 64=root j (s+64).
Proof.
  unfold root. rewrite !Z.pow_add_r by lia.
  rewrite (Z.mul_comm 2 s),Z.pow_mul_r by lia.
  f_equal;ring.
Qed.

Definition clean := forall j, 0<=j<2 -> forall i,0<=i -> ~(2^64|root j D/2^i+1).
Definition tails := forall j, 0<=j<2 -> root j D mod 2^18 = tag j.

Lemma earlier j s v (view:clean) (pj:0<=j<2) (ps:0<=s)
    (observed:root (j+2*s) 64=2^64*v-1) : D<s+64.
Proof.
  destruct (Z_lt_ge_dec D (s+64));[assumption|].
  exfalso. set (i:=D-(s+64)).
  assert (paid:0<=i) by (unfold i;lia).
  apply (view j pj i paid). exists v.
  pose proof (drop j (s+64) i ltac:(lia) paid) as cut.
  replace (s+64+i) with D in cut by (unfold i;lia).
  rewrite cut,<-parity by lia. rewrite observed;ring.
Qed.

Lemma new_length (a:addresses) (view:clean) (endings:tails) n b
    (live:later n) (pos:0<=b) (power:Z.of_nat (RowScale.ways n 16)=2^b) :
    33555469<=Z.log2 (Z.of_nat n).
Proof.
  destruct (measured a n live) as [large digit].
  pose proof (signal _ _ large power) as observed.
  pose proof (Z.div_mod b 2 ltac:(lia)). pose proof (Z.mod_pos_bound b 2 ltac:(lia)).
  set (s:=b/2) in *. set (j:=b mod 2) in *.
  assert (pj:0<=j<2) by lia. assert (ps:0<=s) by lia.
  replace b with (j+2*s) in observed by lia.
  pose proof (earlier _ _ _ view pj ps observed) as after.
  destruct (Z_le_gt_dec 33555469 (Z.log2 (Z.of_nat n)));[assumption|exfalso].
  pose proof (proj2 (Z.log2_spec (Z.of_nat n) ltac:(lia))) as small.
  pose proof (Z.log2_nonneg (Z.of_nat n)).
  pose proof (size_bound n b (Z.succ (Z.log2 (Z.of_nat n))) ltac:(lia) pos
       ltac:(unfold Z.succ;lia) power small) as bill.
  unfold Z.succ in bill.
  set (i:=s+64-D).
  assert (near:0<=i<8278) by (unfold i,D in *;lia).
  assert (meet:s+64=D+i) by (unfold i;lia).
  apply (scan_all j _ i pj digit near).
  unfold word. apply aligns;[lia|].
  pose proof (parity j s ltac:(lia) ps) as link.
  rewrite meet in link. rewrite <-observed,link,drop by (unfold D;lia). apply endings;assumption.
Qed.

Theorem exact_warning (a:addresses) (view:clean) (endings:tails) n
    (small:Z.log2 (Z.of_nat n)<33555469) : warning n 16 <-> n=33%nat.
Proof.
  split.
  - intro paid. destruct (Nat.eq_dec n 33);[assumption|exfalso].
    pose proof ((proj1 (power_rule _ _)) paid) as [_ [b power]].
    apply (f_equal Z.of_nat) in power. unfold OddArithmetic.power in power.
    rewrite Nat2Z.inj_pow in power.
    pose proof (new_length a view endings n (Z.of_nat b) (conj paid n0) (Nat2Z.is_nonneg _) power);lia.
  - intros ->. apply power_rule;exact (RowScale.halfway 16).
Qed.

Definition front := forall n, later n -> 2^105<=Z.of_nat n.
Definition saved u := forall s j:Z,0<=s -> 0<=j<2 -> j+2*s+44<16*u -> s+64<=D.

Theorem clean_limit u : saved u <-> u<=33554434.
Proof.
  unfold saved,D. split.
  - intro f. destruct (Z_le_gt_dec u 33554434);[assumption|].
    specialize (f 268435457 0 ltac:(lia) ltac:(lia) ltac:(lia));lia.
  - intros;lia.
Qed.

Theorem clean_warning (wide:front) (view:clean) n
    (small:Z.log2 (Z.of_nat n)<33554434) : warning n 16 <-> n=33%nat.
Proof.
  split.
  - intro paid. destruct (Nat.eq_dec n 33) as [yes|other];[assumption|exfalso].
    pose proof ((proj1 (power_rule _ _)) paid) as [_ [e power]].
    apply (f_equal Z.of_nat) in power. unfold OddArithmetic.power in power.
    rewrite Nat2Z.inj_pow in power.
    pose proof (wide n (conj paid other)) as big. set (b:=Z.of_nat e) in *.
    change (Z.of_nat (RowScale.ways n 16)=2^b) in power.
    pose proof (signal _ _ big power) as observed.
    pose proof (proj2 (Z.log2_spec (Z.of_nat n) ltac:(lia))) as upper.
    pose proof (Z.log2_nonneg (Z.of_nat n)).
    assert (pos:0<=b) by (unfold b;lia).
    pose proof (size_bound n b (Z.succ (Z.log2 (Z.of_nat n))) ltac:(lia) pos
       ltac:(unfold Z.succ;lia) power upper) as bill.
    pose proof (Z.div_mod b 2 ltac:(lia)). pose proof (Z.mod_pos_bound b 2 ltac:(lia)).
    set (s:=b/2) in *. set (j:=b mod 2) in *.
    replace b with (j+2*s) in observed by lia.
    pose proof (earlier j s _ view ltac:(lia) ltac:(lia) observed).
    unfold Z.succ in bill. unfold D in *;lia.
  - intros ->. apply power_rule;exact (RowScale.halfway 16).
Qed.
