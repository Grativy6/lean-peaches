(* The imported polynomial argument is localized to a bounded nonzero
   value, an order bound, and a divisibility law. Neither a size comparison
   nor any incidence bound is part of this premise. *)
From Stdlib Require Import Arith PeanoNat ZArith Lia List.
Require RowScale ShortPrice.
Require Import Hundredths CountGate.
Open Scope Z_scope.

Definition evaluation (k x y:nat) m d H r :=
  exists j w:Z, 0<=j<=r /\ w<>0 /\ Z.abs w < 2^(bill (level x) (level y) d H) /\
     forall D:Z, (D | Z.of_nat (RowScale.ways y k)) ->
       (D | (Z.of_nat x-Z.of_nat y)^(Z.max 0 (m-j))) -> (D | w).

Definition engine16 :=
  forall x y, (16<x<y)%nat -> base<=level x ->
    forall m d H r, method m d H r -> evaluation 16 x y m d H r.

Lemma lower_pow a b z (pos:0<=a<=b) (big:(2^b|z)) : (2^a|z).
Proof.
  eapply Z.divide_trans;[|exact big].
  replace b with ((b-a)+a) by lia. rewrite Z.pow_add_r by lia.
  apply Z.divide_factor_r.
Qed.

Lemma jump x y t (ord:(x<y)%nat)
    (near:(2^t|Z.of_nat y-Z.of_nat x)) : t<=level y.
Proof.
  pose proof (Z.divide_pos_le _ (Z.of_nat y-Z.of_nat x) ltac:(lia) near) as bound.
  pose proof (proj2 (Nat.log2_spec y ltac:(lia))) as lt.
  apply Nat2Z.inj_lt in lt. rewrite Nat2Z.inj_pow in lt.
  change (Z.of_nat y < 2^Z.of_nat (S (Nat.log2 y))) in lt.
  assert (t<Z.of_nat (S (Nat.log2 y))).
  { apply (proj2 (Z.pow_lt_mono_r_iff 2 t (Z.of_nat (S (Nat.log2 y))) ltac:(lia) ltac:(lia))); lia. }
  unfold level;lia.
Qed.

Lemma impossible k x y m d H r a b
    (one:evaluation k x y m d H r) (pos:0<=a)
    (near: (2^a|Z.of_nat y-Z.of_nat x)) (deep:paid k y b)
    (left:bill (level x) (level y) d H<=b)
    (right:bill (level x) (level y) d H<=a*Z.max 0 (m-r)) : False.
Proof.
  destruct one as [j [w [[small hi] [nz [size obey]]]]].
  set (price:=bill (level x) (level y) d H) in *.
  assert (0<=price).
  { destruct (Z_lt_ge_dec price 0);[rewrite Z.pow_neg_r in size by lia|];lia. }
  assert (dv:(2^price | w)).
  { apply obey;[apply (lower_pow _ b);auto;lia|].
    apply (lower_pow _ (a*Z.max 0 (m-j))).
    - split;[assumption|]. eapply Z.le_trans;[exact right|].
      apply Z.mul_le_mono_nonneg_l;lia.
    - rewrite Z.pow_mul_r by lia.
      destruct near as [u eq].
      exists ((-u)^Z.max 0 (m-j)).
      replace (Z.of_nat x-Z.of_nat y) with ((-u)*2^a) by lia.
      apply Z.pow_mul_l. }
  apply (proj2 (Z.divide_abs_r (2^price) w)) in dv.
  pose proof (Z.divide_pos_le _ (Z.abs w) ltac:(lia) dv). lia.
Qed.

Lemma ordered16 (cal:early) (boxes:engine16) x y (less:(x<y)%nat)
    (ox:qualifies x) (oy:qualifies y) (same:(x mod 16=y mod 16)%nat) : False.
Proof.
  pose proof (beyond _ cal ox) as large.
  destruct ox as [xl tx]. destruct oy as [_ ty].
  pose proof (Nat.log2_le_mono x y ltac:(lia)).
  assert (mono:level x<=level y) by (unfold level;lia).
  pose proof (rates (level x)). pose proof (rates (level y)).
  assert (pos:0<=need (level x)) by (unfold base in large;lia).
  assert (sy:paid 16 y (need (level x))) by (eapply paid_less;[|exact ty];lia).
  assert (near:(2^(4+need (level x))|Z.of_nat y-Z.of_nat x)).
  { replace (need (level x)) with (Z.of_nat (Z.to_nat (need (level x)))) in tx,sy |- * by lia.
    exact (share x y _ same tx sy). }
  pose proof (jump _ _ _ less near).
  destruct (full_quote (level x) (level y) large ltac:(lia)) as [m [d [h [r [met [left right]]]]]].
  eapply impossible;[exact (boxes x y ltac:(lia) large m d h r met)|exact pos| |exact ty|exact left|exact right].
  eapply lower_pow;[|exact near];lia.
Qed.

Theorem unique16 (cal:early) (boxes:engine16) x y
    (ox:qualifies x) (oy:qualifies y) (same:(x mod 16=y mod 16)%nat) : x=y.
Proof.
  destruct (Nat.lt_trichotomy x y) as [lt|[eq|gt]];[|assumption|];exfalso.
  - exact (ordered16 cal boxes x y lt ox oy same).
  - exact (ordered16 cal boxes y x gt oy ox (eq_sym same)).
Qed.

Theorem closes (cal:early) (boxes:engine16) x y (ox:qualifies x) (no:~hit x 16)
    (same:(x mod 16=y mod 16)%nat) : hit y 16 <-> y=33%nat.
Proof.
  split;[intro h|intros ->;exact (RowScale.halfway 16)].
  destruct (Nat.eq_dec y 33) as [eq|ne]; [exact eq|].
  pose proof (strong_paid y (additional y cal h ne)) as oy.
  rewrite <- (unique16 cal boxes x y ox oy same) in h. contradiction.
Qed.
