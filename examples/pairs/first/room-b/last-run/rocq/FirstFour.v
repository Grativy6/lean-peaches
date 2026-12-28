(* Read the high end by integer comparisons only. The 32 guard
   places in the normalized root have room for the unscaling error. *)
From Stdlib Require Import Arith List ZArith Lia.
Require Import PolynomialRows BothSides.
Require RowScale OddArithmetic ShortPrice FlatRoster.
Import ListNotations.
Open Scope bool_scope.
Open Scope Z_scope.
Local Abbreviation z := Z.of_nat.

Definition prefixes:list Z := [7130806;7446514;7776199;8120481;4240002;4427723;4623755;4828466;5042241;5265480;5498603;5742047;5996269;6261746;6538978;6828483].
Definition high j := nth (Z.to_nat j) prefixes 0.
Definition lift b := (b+44)/16.
Definition scaled j := fact 16*2^(j+16*(54-lift j)).
Definition head n := n/2^(Z.log2 n-22).
Definition taps x := 8*(x/2^18 mod 2)+4*(x/2^14 mod 2)+2*(x/2^12 mod 2)+x mod 2.
Definition code r := (lift r mod 3,taps (high (r mod 16))).
Definition read n := (Z.log2 n mod 3,taps (head n)).

Definition bounds j :=
  let x:=high j in
    (2^22<=?x) && (x<?2^23) && ((x*2^32)^16<=?scaled j) && (scaled j<?((x+1)*2^32-16)^16).

Lemma table j (small:0<=j<16) : let x:=high j in
   2^22<=x /\ x<2^23 /\ (x*2^32)^16<=scaled j /\ scaled j<((x+1)*2^32-16)^16.
Proof.
  assert (ok:forallb (fun n=>bounds (z n)) (seq 0 16)=true) by (vm_compute;reflexivity).
  rewrite forallb_forall in ok.
  specialize (ok (Z.to_nat j) ltac:(apply in_seq;lia)).
  rewrite Z2Nat.id in ok by lia. unfold bounds in ok. cbn zeta in *.
  rewrite !Bool.andb_true_iff,!Z.leb_le,!Z.ltb_lt in ok. tauto.
Qed.

Lemma paid_low x k (live:z k<=x) :
    (x-z k)^z k<=falling k x /\ falling k x<=poly k x /\ 0<=falling k x.
Proof.
  induction k as [|i ih].
  - cbn [falling poly]. rewrite Z.pow_0_r;lia.
  - specialize (ih ltac:(lia)). cbn [poly falling]. rewrite !Nat2Z.inj_succ.
    split.
    + rewrite Z.pow_succ_r by lia. apply Z.mul_le_mono_nonneg;try lia.
      eapply Z.le_trans;[|exact (proj1 ih)].
        apply Z.pow_le_mono_l;lia.
    + nia.
Qed.

Lemma bracket n b (highN:16<=z n) (power:RowScale.ways n 16=(2^b)%nat) :
    (z n-16)^16<=fact 16*2^z b /\ fact 16*2^z b<(z n)^16.
Proof.
  pose proof (proj1 (paid_low (z n) 16 highN)) as lo.
  pose proof (proj1 (proj2 (paid_low (z n) 16 highN))) as step.
  pose proof (slack (z n-16)) as eq.
  replace (z n-16+16) with (z n) in eq by ring.
  assert (pos:0<eval (z n-16) spare) by (apply strict;[lia|vm_compute;reflexivity]).
  assert (e:poly 16 (z n)=fact 16*2^z b) by (rewrite poly_eq,power,Nat2Z.inj_pow;reflexivity).
  change ((z n-16)^16<=falling 16 (z n)) in lo;lia.
Qed.

Theorem locate n b (large:864<=b) (more:16<=n)
    (lo:(n-16)^16<=fact 16*2^b) (hi:fact 16*2^b<n^16) :
    Z.log2 n=lift b /\ head n=high (b mod 16).
Proof.
  pose proof (Z.div_mod b 16 ltac:(lia)) as split.
  pose proof (Z.mod_pos_bound b 16 ltac:(lia)) as dj.
  set (j:=b mod 16) in *. set (x:=high j).
  set (u:=lift b-54).
  assert (parts:0<=u /\ j+16*(54-lift j)+u*16=b /\ 0<=54-lift j).
  { unfold u,lift. pose proof (Z.div_mod (b+44) 16 ltac:(lia)).
    pose proof (Z.mod_pos_bound (b+44) 16 ltac:(lia)).
    pose proof (Z.div_mod (j+44) 16 ltac:(lia)).
    pose proof (Z.mod_pos_bound (j+44) 16 ltac:(lia)). lia. }
  destruct (table j dj) as [p0 [p1 [c0 c1]]]. fold x in p0,p1,c0,c1.
  assert (scale:scaled j*(2^u)^16=fact 16*2^b).
  { clear -parts dj. unfold scaled. rewrite <- (Z.pow_mul_r 2 u 16) by lia.
    rewrite <-Z.mul_assoc,<-Z.pow_add_r by lia.
    rewrite (proj1 (proj2 parts));reflexivity. }
  pose proof (Z.pow_pos_nonneg 2 u ltac:(lia) ltac:(lia)) as pos.
  assert (base:0<(2^u)^16) by (apply Z.pow_pos_nonneg;lia).
  assert (low:x*2^32*2^u<n).
  { apply (proj2 (Z.pow_lt_mono_l_iff (x*2^32*2^u) n 16 ltac:(clear -pos p0;nia) ltac:(lia) ltac:(lia))).
    rewrite Z.pow_mul_l. eapply Z.le_lt_trans;[exact (Z.mul_le_mono_nonneg_r _ _ _ (Z.lt_le_incl _ _ base) c0)|].
    rewrite scale;exact hi. }
  assert (top:n-16<((x+1)*2^32-16)*2^u).
  { apply (proj2 (Z.pow_lt_mono_l_iff (n-16) (((x+1)*2^32-16)*2^u) 16 ltac:(lia) ltac:(clear -pos p0;nia) ltac:(lia))).
    rewrite Z.pow_mul_l. eapply Z.le_lt_trans;[|exact (proj1 (Z.mul_lt_mono_pos_r _ _ _ base) c1)].
    rewrite scale;exact lo. }
  clear c0 c1 base scale lo hi.
  assert (up:n<(x+1)*2^32*2^u) by nia.
  assert (l:2^(lift b)<=n).
  { replace (lift b) with (22+32+u) by (unfold u;lia).
    rewrite Z.pow_add_r,Z.pow_add_r by lia;nia. }
  assert (v:n<2^(lift b+1)).
  { replace (lift b+1) with (23+32+u) by (unfold u;lia).
    rewrite Z.pow_add_r,Z.pow_add_r by lia;nia. }
  apply Z.log2_le_pow2 in l;[|lia]. apply Z.log2_lt_pow2 in v;[|lia].
  assert (len:Z.log2 n=lift b) by lia. split;[assumption|].
  unfold head. rewrite len. replace (lift b-22) with (32+u) by (unfold u;lia).
  rewrite Z.pow_add_r by lia. fold j x.
  apply Z.le_antisymm.
  - assert (lo2:n/(2^32*2^u)<x+1) by (apply Z.div_lt_upper_bound;nia). lia.
  - apply Z.div_le_lower_bound;nia.
Qed.
