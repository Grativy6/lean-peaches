From Stdlib Require Import Arith PeanoNat Lia.

(* A power-of-two envelope with no real exponentiation. *)
Lemma double_log k : 6<=k -> 8*S k<=2^k.
Proof.
  intro h;induction h as [|k h IH].
  - change (56<=64);lia.
  - rewrite Nat.pow_succ_r';lia.
Qed.

Lemma eighth s (h:64<=s) : s^8<=2^s.
Proof.
  destruct (Nat.log2_spec s ltac:(lia)) as [a b].
  pose proof (Nat.log2_le_mono 64 s h) as E.
  change (6<=Nat.log2 s) in E.
  pose proof (double_log _ E) as c.
  eapply Nat.le_trans;[apply Nat.pow_le_mono_l;exact (Nat.lt_le_incl _ _ b)|].
  rewrite <-Nat.pow_mul_r. apply Nat.pow_le_mono_r;lia.
Qed.

Lemma contrast n s v (large:64<=s) (much:s*s+8*v<8*n) :
    (s^2)^s*4^v < 4^n.
Proof.
  assert (four:((s^2)^s*4^v)^4 < (4^n)^4).
  { rewrite Nat.pow_mul_l.
    assert (K:((s^2)^s)^4 <= 2^(s*s)).
    { rewrite <- !Nat.pow_mul_r.
      replace (2*(s*4)) with (8*s) by ring.
      rewrite !Nat.pow_mul_r. apply Nat.pow_le_mono_l,eighth;easy. }
    eapply Nat.le_lt_trans;[exact (Nat.mul_le_mono_r _ _ ((4^v)^4) K)|].
    replace 4 with (2^2) at 1 3 by easy.
    rewrite <- !Nat.pow_mul_r. rewrite <-Nat.pow_add_r.
    apply Nat.pow_lt_mono_r;lia. }
  destruct (lt_dec ((s^2)^s*4^v) (4^n));[easy|].
  exfalso;apply (Nat.lt_irrefl ((4^n)^4)). eapply Nat.le_lt_trans;[|exact four].
  apply Nat.pow_le_mono_l;lia.
Qed.

Theorem height n (big:2048<=n) :
    S (n+n) * ((2*n)^Nat.sqrt (2*n)*4^(2*n/3)) < 4^n.
Proof.
  pose proof (Nat.sqrt_spec (2*n) ltac:(lia)) as T.
  set (t:=Nat.sqrt (2*n)) in *.
  assert (le:64<=S t) by nia.
  assert (bound:S (n+n) * (2*n)^t <= ((S t)^2)^(S t)).
  { rewrite (Nat.pow_succ_r' ((S t)^2) t),Nat.pow_2_r.
    apply Nat.mul_le_mono;[lia|apply Nat.pow_le_mono_l;lia]. }
  rewrite Nat.mul_assoc.
  apply Nat.le_lt_trans with (m:=((S t)^2)^(S t) * 4^(2*n/3)).
  - apply Nat.mul_le_mono_r;easy.
  - apply contrast;[easy|].
    pose proof (Nat.div_mod (2*n) 3 ltac:(lia)).
    nia.
Qed.
