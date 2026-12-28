(* Only the floor-logarithm cutoff enters through a calibration promise.
   The binomial growth and sharing of digits are proved below. *)
From Stdlib Require Import Arith PeanoNat ZArith Lia List.
Require RowScale OddArithmetic FlatRoster PublicCounter ShiftedRow ShortPrice.
Require Import Hundredths.
Open Scope nat_scope.

Definition hit := RowScale.hit.
Definition warning n k :=
  Nat.log2_up (RowScale.ways n k + if k <? n then 1 else 0)=S (Nat.log2_up (RowScale.ways n k)).

(* Reuse the width test in Room A's SevenLamps, with the same Pascal sum. *)
Lemma width_edge m (pos:0<m) :
    Nat.log2_up (S m)=S (Nat.log2_up m) <-> exists b,m=2^b.
Proof.
  split.
  - intro extra. exists (Nat.log2_up m).
    destruct (Nat.eq_dec m 1) as [same|ne];[subst;reflexivity|].
    pose proof (Nat.log2_up_spec m ltac:(lia)).
    assert (hi:~S m<=2^Nat.log2_up m).
    { intro h. apply (proj1 (Nat.log2_up_le_pow2 (S m) _ ltac:(lia))) in h. lia. }
    lia.
  - intros [b eq]. subst. rewrite Nat.log2_up_succ_pow2,Nat.log2_up_pow2;lia.
Qed.

Theorem power_rule n k : warning n k <-> hit n k.
Proof.
  unfold warning,hit,RowScale.hit,OddArithmetic.power.
  pose proof (RowScale.larger n 0 k (Nat.le_0_l _)) as lo.
  change (1<=RowScale.ways n k) in lo.
  destruct (Nat.ltb_spec k n).
  - rewrite Nat.add_1_r,width_edge by lia. tauto.
  - rewrite Nat.add_0_r. split;[lia|intros [h _];lia].
Qed.

Lemma many e w j n (room:2^(e+w)+j<=n) (small:j<=2^e) :
    2^(w*j)<=FlatRoster.bin n j.
Proof.
  revert n room small. induction j as [|j ih];intros n room small.
  - rewrite Nat.mul_0_r,FlatRoster.left. apply Nat.le_refl.
  - destruct n;[lia|].
    specialize (ih n ltac:(lia) ltac:(lia)).
    apply (proj2 (Nat.mul_le_mono_pos_l _ _ (S j) ltac:(lia))).
    rewrite FlatRoster.count, Nat.mul_succ_r,Nat.pow_add_r.
    rewrite (Nat.mul_comm (2^(w*j))),Nat.mul_assoc.
    apply Nat.mul_le_mono;[|exact ih].
    eapply Nat.le_trans;[apply Nat.mul_le_mono_r;exact small|].
    rewrite <-Nat.pow_add_r. lia.
Qed.

Lemma count_floor e k x (live:0<x) (cost:k<=2^e) (width:e+1<=Nat.log2 x) :
    2^((Nat.log2 x-e-1)*k)<=RowScale.ways x k.
Proof.
  set (w:=Nat.log2 x-e-1). pose proof (Nat.log2_spec x live) as [bound _].
  replace (Nat.log2 x) with (S (e+w)) in bound by (unfold w;lia).
  rewrite Nat.pow_succ_r' in bound.
  pose proof (Nat.pow_le_mono_r 2 e (e+w) ltac:(lia) ltac:(lia)).
  pose proof (many e w k x ltac:(lia) cost) as lower.
  destruct k.
  - rewrite FlatRoster.left in lower;exact lower.
  - cbn [RowScale.ways];lia.
Qed.

Definition level n := Z.of_nat (Nat.log2 n).
Definition paid k n d := (2^d | Z.of_nat (RowScale.ways n k))%Z.
Definition qualifies n := 16<n /\ paid 16 n (need (level n)).
Definition strong n := 16<n /\ paid 16 n (10*level n)%Z.
Definition early :=
  forall x,16<x -> (level x<base)%Z -> forall d,
    paid 16 x d -> (d<=level x+27 /\ (x<>33%nat -> d<=level x+18))%Z.

Lemma paid_less k x a b (lo:(0<=a<=b)%Z) (up:paid k x b) : paid k x a.
Proof.
  unfold paid in *. eapply Z.divide_trans;[|exact up].
  replace b with ((b-a)+a)%Z by lia. rewrite Z.pow_add_r by lia. apply Z.divide_factor_r.
Qed.

Lemma payment k x d : paid k x (Z.of_nat d) <->
    Nat.divide (2^d) (RowScale.ways x k).
Proof.
  unfold paid. change (2^Z.of_nat d)%Z with (Z.of_nat 2^Z.of_nat d)%Z.
  rewrite <-Nat2Z.inj_pow. split.
  - intros [t eq]. exists (Z.to_nat t).
    pose proof (Nat.pow_nonzero 2 d ltac:(lia)).
    assert (0<=t)%Z by nia. nia.
  - intros [t eq]. exists (Z.of_nat t);nia.
Qed.

Lemma has_size e k x b (power:RowScale.ways x k=2^b)
    (low:k<=2^e) (big:e+1<=Nat.log2 x) (live:0<x) :
    (Nat.log2 x-e-1)*k<=b.
Proof.
  apply (proj2 (Nat.pow_le_mono_r_iff 2 _ _ ltac:(lia))).
  rewrite <-power. exact (count_floor e k x live low big).
Qed.

Lemma strong_paid n (test:strong n) : qualifies n.
Proof.
  destruct test as [live hit]. split;[exact live|].
  eapply paid_less; [|exact hit].
  pose proof (rates (level n)). unfold level in *;lia.
Qed.

Lemma beyond n (cal:early) (test:qualifies n) : (base<=level n)%Z.
Proof.
  destruct test as [live paid]. destruct (Z_le_gt_dec base (level n));[assumption|].
  destruct (cal n live ltac:(lia) _ paid) as [bound _].
  assert (low:4<=Nat.log2 n) by (apply (proj1 (Nat.log2_le_pow2 n 4 ltac:(lia)));change (16<=n);lia).
  pose proof (rates (level n)). unfold level in *;lia.
Qed.

Lemma hit_size n k (h:hit n k) :
    k<n /\ exists b,2*k<=b /\ RowScale.ways n k=2^b /\ paid k n (Z.of_nat b).
Proof.
  destruct (ShortPrice.half_count _ _ h) as [_ major].
  destruct h as [live [b power]]. split;[exact live|].
  exists b. unfold OddArithmetic.power in *. split;[|split;[exact power|apply payment;rewrite power;apply Nat.divide_refl]].
  rewrite power in major. apply (proj2 (Nat.pow_le_mono_r_iff 2 _ _ ltac:(lia))).
  apply Nat.divide_pos_le;[pose proof (Nat.pow_nonzero 2 b ltac:(lia));lia|exact major].
Qed.

Lemma additional n (cal:early) (h:hit n 16) (other:n<>33) : strong n.
Proof.
  destruct (hit_size _ _ h) as [live [b [lo [power avail]]]].
  change (32<=b) in lo.
  assert (top:14<=Nat.log2 n).
  { destruct (Nat.le_gt_cases 14 (Nat.log2 n));[assumption|].
    pose proof (proj2 (cal n live ltac:(unfold level,base;lia) _ avail) other).
    unfold level in *;lia. }
  pose proof (has_size 4 16 n b power ltac:(change (16<=16);lia) ltac:(lia) ltac:(lia)) as edge.
  split;[exact live|].
  apply (paid_less _ _ _ (Z.of_nat b)); [unfold level;lia|].
  exact avail.
Qed.

Lemma share x y d (same:x mod 16=y mod 16) (a:paid 16 x (Z.of_nat d))
    (b:paid 16 y (Z.of_nat d)) :
    (2^(4+Z.of_nat d) | Z.of_nat y - Z.of_nat x)%Z.
Proof.
  assert (low:forall x, paid 16 x (Z.of_nat d) -> PublicCounter.snap d x=0).
  { intros n val. unfold PublicCounter.snap,PublicCounter.pow.
    rewrite ShiftedRow.read_row.
    unfold paid in val.
    rewrite Nat2Z.inj_pow.
    change (Z.to_nat (Z.of_nat (RowScale.ways n 16) mod 2^Z.of_nat d)=0).
    rewrite (proj2 (Z.mod_divide _ (2^Z.of_nat d) ltac:(pose proof (Z.pow_pos_nonneg 2 (Z.of_nat d) ltac:(lia) ltac:(lia));lia)) val).
    reflexivity. }
  assert (snap:PublicCounter.snap d x=PublicCounter.snap d y) by (rewrite !low by assumption;reflexivity).
  pose proof (PublicCounter.public_index d x y same snap) as e.
  rewrite <- PublicCounter.period_size in e. unfold PublicCounter.pow in e.
  pose proof (Nat.div_mod x (2^(4+d)) ltac:(apply Nat.pow_nonzero;lia)) as dx.
  pose proof (Nat.div_mod y (2^(4+d)) ltac:(apply Nat.pow_nonzero;lia)) as dy.
  replace (4+Z.of_nat d)%Z with (Z.of_nat (4+d)) by lia.
  exists (Z.of_nat (y/2^(4+d))-Z.of_nat (x/2^(4+d)))%Z.
  replace 2%Z with (Z.of_nat 2) by reflexivity. rewrite <-Nat2Z.inj_pow;nia.
Qed.
