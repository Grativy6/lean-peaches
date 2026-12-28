From Stdlib Require Import Arith PeanoNat ZArith Lia Bool Ring List.
Require Import PolynomialRows SplitRows ThreeCorners Segment ScaledRows WordScale
               MixedTail SmallWeights RawPrefix ReadingLayer.
Require WordLifts FlatRoster.
Import ListNotations.
Open Scope Z_scope.
Require Import HeadDegree DiskBudget Selected Motion Peg TwoPegs TwelveChecks
    ThreeLevels BandPrices QuietSpan.
Require DepthWords.
Local Opaque headrow.

Definition vote (x w b:Z) (u v:nat) := if x mod w =? b then u else v.

Lemma pack k d p l r (lo:(8<=d)%nat)
    (a:priced k d 138 d p) (b:priced k (S d) 138 (S d) l)
    (c:priced k d (138+bits d) (S d) r)
    (pay:(p=l+r+DepthWords.charge (Z.of_nat k) d)%nat) :
    drops k 138 d (DepthWords.charge (Z.of_nat k) d).
Proof. exact (full k d _ lo p l r (paid_for _ _ _ _ _ a)
  (paid_for _ _ _ _ _ b) (paid_for _ _ _ _ _ c) pay). Qed.

Lemma cost8 x n : DepthWords.charge x 8=n ->
  (x mod 512=187 \/ x mod 512=206 \/ x mod 512=315 \/ x mod 512=334) /\ n=2%nat \/
  ~(x mod 512=187 \/ x mod 512=206 \/ x mod 512=315 \/ x mod 512=334) /\ n=O.
Proof.
  unfold DepthWords.charge. change (DepthWords.test x 8) with (DepthWords.gate x).
  pose proof (DepthWords.low x). destruct (DepthWords.gate x);intuition congruence.
Qed.

Lemma pay_even_8 (x:Z) (e:x mod 2=0) :
  (vote x 128 78 3 1 =
    vote x 512 78 3 1 + vote x 512 462 2 0 + DepthWords.charge x 8)%nat.
Proof.
  pose proof (cost8 _ _ (eq_refl (DepthWords.charge x 8))) as bill.
  pose proof (Z.mod_pos_bound x 128 ltac:(lia)).
  pose proof (Z.mod_pos_bound (x/128) 4 ltac:(lia)).
  pose proof (Z.div_mod x 2 ltac:(lia)).
  pose proof (Z.div_mod x 128 ltac:(lia)).
  unfold vote. change 512 with (128*4)%Z in *. rewrite (Z.rem_mul_r x 128 4) in * by lia.
  repeat match goal with |-context[Z.eqb ?u ?v]=>destruct (Z.eqb_spec u v) end;lia.
Qed.

Lemma even8 k (p:Z.of_nat k mod 2=0) : drops k 138 8 (DepthWords.charge (Z.of_nat k) 8).
Proof.
  pose proof (on_even k p) as f.
  pose proof (degree3 _ _ _ _ 8 f ltac:(lia)) as up.
  pose proof (degree3 _ _ _ _ 9 f ltac:(lia)) as left.
  assert (par:(bits 1|Z.of_nat k-462)) by
    (apply WordLifts.mod_equal;change (bits 1) with 2;rewrite p;reflexivity).
  pose proof (other k 8 462 9 2 ltac:(lia) ltac:(lia) par ltac:(lia) ltac:(lia) right_even_8) as right.
  exact (pack k 8 _ _ _ ltac:(lia) up left right (pay_even_8 _ p)).
Qed.

Lemma pay_even_9 (x:Z) (e:x mod 2=0) :
  (vote x 512 78 3 1 =
    vote x 2048 78 3 1 + vote x 2048 590 2 0 + DepthWords.charge x 9)%nat.
Proof.
  change (DepthWords.charge x 9) with (if (x mod 2048=?1102) || (x mod 2048=?1614) || (x mod 1024=?571) then 2%nat else O).
  unfold vote.
  pose proof (Z.div_mod x 2 ltac:(lia)).
  pose proof (Z.div_mod x 512 ltac:(lia)).
  pose proof (Z.mod_pos_bound x 512 ltac:(lia)).
  pose proof (Z.mod_pos_bound (x/512) 4 ltac:(lia)).
  change 2048 with (512*4)%Z in *. rewrite (Z.rem_mul_r x 512 4) in * by lia.
  pose proof (Z.div_mod x 1024 ltac:(lia)).
  pose proof (Z.mod_pos_bound x 1024 ltac:(lia)).
  repeat match goal with |-context[Z.eqb ?u ?v]=>destruct (Z.eqb_spec u v) end;cbn [negb orb andb];lia.
Qed.

Lemma even9 k (p:Z.of_nat k mod 2=0) : drops k 138 9 (DepthWords.charge (Z.of_nat k) 9).
Proof.
  pose proof (on_even k p) as f.
  pose proof (degree3 _ _ _ _ 9 f ltac:(lia)) as up.
  pose proof (degree3 _ _ _ _ 10 f ltac:(lia)) as left.
  assert (par:(bits 1|Z.of_nat k-590)) by
    (apply WordLifts.mod_equal;change (bits 1) with 2;rewrite p;reflexivity).
  pose proof (other k 9 590 11 2 ltac:(lia) ltac:(lia) par ltac:(lia) ltac:(lia) right_even_9) as right.
  exact (pack k 9 _ _ _ ltac:(lia) up left right (pay_even_9 _ p)).
Qed.


Lemma pay_even_10 (x:Z) (e:x mod 2=0) :
  (vote x 2048 78 3 1 =
    vote x 8192 2126 3 1 + vote x 8192 4174 2 0 + DepthWords.charge x 10)%nat.
Proof.
  change (DepthWords.charge x 10) with (if (x mod 8192=?78) || (x mod 8192=?6222) then 2%nat else O).
  unfold vote.
  pose proof (Z.div_mod x 2 ltac:(lia)).
  pose proof (Z.div_mod x 2048 ltac:(lia)).
  pose proof (Z.mod_pos_bound x 2048 ltac:(lia)).
  pose proof (Z.mod_pos_bound (x/2048) 4 ltac:(lia)).
  change 8192 with (2048*4)%Z in *. rewrite (Z.rem_mul_r x 2048 4) in * by lia.
  repeat match goal with |-context[Z.eqb ?u ?v]=>destruct (Z.eqb_spec u v) end;cbn [negb orb andb];lia.
Qed.

Lemma even10 k (p:Z.of_nat k mod 2=0) : drops k 138 10 (DepthWords.charge (Z.of_nat k) 10).
Proof.
  pose proof (on_even k p) as f.
  pose proof (degree3 _ _ _ _ 10 f ltac:(lia)) as up.
  pose proof (degree3 _ _ _ _ 11 f ltac:(lia)) as left.
  assert (par:(bits 1|Z.of_nat k-4174)) by
    (apply WordLifts.mod_equal;change (bits 1) with 2;rewrite p;reflexivity).
  pose proof (other k 10 4174 13 2 ltac:(lia) ltac:(lia) par ltac:(lia) ltac:(lia) right_even_10) as right.
  exact (pack k 10 _ _ _ ltac:(lia) up left right (pay_even_10 _ p)).
Qed.


Lemma pay_even_11 (x:Z) (e:x mod 2=0) :
  (vote x 8192 2126 3 1 =
    vote x 32768 26702 3 1 + vote x 32768 2126 2 0 + DepthWords.charge x 11)%nat.
Proof.
  change (DepthWords.charge x 11) with (if (x mod 32768=?10318) || (x mod 32768=?18510) then 2%nat else O).
  unfold vote.
  pose proof (Z.div_mod x 2 ltac:(lia)).
  pose proof (Z.div_mod x 8192 ltac:(lia)).
  pose proof (Z.mod_pos_bound x 8192 ltac:(lia)).
  pose proof (Z.mod_pos_bound (x/8192) 4 ltac:(lia)).
  change 32768 with (8192*4)%Z in *. rewrite (Z.rem_mul_r x 8192 4) in * by lia.
  repeat match goal with |-context[Z.eqb ?u ?v]=>destruct (Z.eqb_spec u v) end;cbn [negb orb andb];lia.
Qed.

Lemma even11 k (p:Z.of_nat k mod 2=0) : drops k 138 11 (DepthWords.charge (Z.of_nat k) 11).
Proof.
  pose proof (on_even k p) as f.
  pose proof (degree3 _ _ _ _ 11 f ltac:(lia)) as up.
  pose proof (degree3 _ _ _ _ 12 f ltac:(lia)) as left.
  assert (par:(bits 1|Z.of_nat k-2126)) by
    (apply WordLifts.mod_equal;change (bits 1) with 2;rewrite p;reflexivity).
  pose proof (other k 11 2126 15 2 ltac:(lia) ltac:(lia) par ltac:(lia) ltac:(lia) right_even_11) as right.
  exact (pack k 11 _ _ _ ltac:(lia) up left right (pay_even_11 _ p)).
Qed.


Lemma pay_even_12 (x:Z) (e:x mod 2=0) :
  (vote x 32768 26702 3 1 =
    vote x 131072 125006 3 1 + vote x 131072 92238 2 0 + DepthWords.charge x 12)%nat.
Proof.
  change (DepthWords.charge x 12) with (if (x mod 131072=?26702) || (x mod 131072=?59470) then 2%nat else O).
  unfold vote.
  pose proof (Z.div_mod x 2 ltac:(lia)).
  pose proof (Z.div_mod x 32768 ltac:(lia)).
  pose proof (Z.mod_pos_bound x 32768 ltac:(lia)).
  pose proof (Z.mod_pos_bound (x/32768) 4 ltac:(lia)).
  change 131072 with (32768*4)%Z in *. rewrite (Z.rem_mul_r x 32768 4) in * by lia.
  repeat match goal with |-context[Z.eqb ?u ?v]=>destruct (Z.eqb_spec u v) end;cbn [negb orb andb];lia.
Qed.

Lemma even12 k (p:Z.of_nat k mod 2=0) : drops k 138 12 (DepthWords.charge (Z.of_nat k) 12).
Proof.
  pose proof (on_even k p) as f.
  pose proof (degree3 _ _ _ _ 12 f ltac:(lia)) as up.
  pose proof (degree3 _ _ _ _ 13 f ltac:(lia)) as left.
  assert (par:(bits 1|Z.of_nat k-92238)) by
    (apply WordLifts.mod_equal;change (bits 1) with 2;rewrite p;reflexivity).
  pose proof (other k 12 92238 17 2 ltac:(lia) ltac:(lia) par ltac:(lia) ltac:(lia) right_even_12) as right.
  exact (pack k 12 _ _ _ ltac:(lia) up left right (pay_even_12 _ p)).
Qed.


Lemma pay_even_13 (x:Z) (e:x mod 2=0) :
  (vote x 131072 125006 3 1 =
    vote x 262144 256078 2 1 + vote x 262144 256078 1 0 + DepthWords.charge x 13)%nat.
Proof.
  change (DepthWords.charge x 13) with (if x mod 262144=?125006 then 2%nat else O).
  unfold vote.
  pose proof (Z.div_mod x 2 ltac:(lia)).
  pose proof (Z.div_mod x 131072 ltac:(lia)).
  pose proof (Z.mod_pos_bound x 131072 ltac:(lia)).
  pose proof (Z.mod_pos_bound (x/131072) 2 ltac:(lia)).
  change 262144 with (131072*2)%Z in *. rewrite (Z.rem_mul_r x 131072 2) in * by lia.
  repeat match goal with |-context[Z.eqb ?u ?v]=>destruct (Z.eqb_spec u v) end;cbn [negb orb andb];lia.
Qed.

Lemma even13 k (p:Z.of_nat k mod 2=0) : drops k 138 13 (DepthWords.charge (Z.of_nat k) 13).
Proof.
  pose proof (on_even k p) as f.
  pose proof (degree3 _ _ _ _ 13 f ltac:(lia)) as up.
  pose proof (degree2 _ _ _ _ 14 f ltac:(lia)) as left.
  assert (par:(bits 1|Z.of_nat k-256078)) by
    (apply WordLifts.mod_equal;change (bits 1) with 2;rewrite p;reflexivity).
  pose proof (other k 13 256078 18 1 ltac:(lia) ltac:(lia) par ltac:(lia) ltac:(lia) right_even_13) as right.
  exact (pack k 13 _ _ _ ltac:(lia) up left right (pay_even_13 _ p)).
Qed.


Lemma pay_even_70 (x:Z) (e:x mod 2=0) :
  (vote x 18889465931478580854784 7699581298329487665230 2 1 =
    vote x 18889465931478580854784 7699581298329487665230 0 1 + vote x 75557863725914323419136 7699581298329487665230 2 0 + DepthWords.charge x 70)%nat.
Proof.
  change (DepthWords.charge x 70) with (if (x mod 18889465931478580854784=?7699581298329487665230) && negb (x mod 75557863725914323419136=?7699581298329487665230) then 2%nat else O).
  unfold vote.
  pose proof (Z.div_mod x 2 ltac:(lia)).
  pose proof (Z.div_mod x 18889465931478580854784 ltac:(lia)).
  pose proof (Z.mod_pos_bound x 18889465931478580854784 ltac:(lia)).
  pose proof (Z.mod_pos_bound (x/18889465931478580854784) 4 ltac:(lia)).
  change 75557863725914323419136 with (18889465931478580854784*4)%Z in *. rewrite (Z.rem_mul_r x 18889465931478580854784 4) in * by lia.
  repeat match goal with |-context[Z.eqb ?u ?v]=>destruct (Z.eqb_spec u v) end;cbn [negb orb andb];lia.
Qed.

Lemma even70 k (p:Z.of_nat k mod 2=0) : drops k 138 70 (DepthWords.charge (Z.of_nat k) 70).
Proof.
  pose proof (on_even k p) as f.
  pose proof (degree2 _ _ _ _ 70 f ltac:(lia)) as up.
  pose proof (degree0 _ _ _ _ f) as left.
  assert (par:(bits 1|Z.of_nat k-evenRef)) by
    (apply WordLifts.mod_equal;change (bits 1) with 2;rewrite p;reflexivity).
  pose proof (other k 70 evenRef 76 2 ltac:(vm_compute;discriminate) ltac:(lia) par ltac:(lia) ltac:(lia) right_even_70) as right.
  exact (pack k 70 _ _ _ ltac:(lia) up left right (pay_even_70 _ p)).
Qed.


Lemma pay_odd_8 (x:Z) (e:x mod 2=1) :
  (vote x 128 59 3 1 =
    vote x 512 59 3 1 + vote x 512 443 2 0 + DepthWords.charge x 8)%nat.
Proof.
  pose proof (cost8 _ _ (eq_refl (DepthWords.charge x 8))) as bill.
  unfold vote.
  pose proof (Z.div_mod x 2 ltac:(lia)).
  pose proof (Z.div_mod x 128 ltac:(lia)).
  pose proof (Z.mod_pos_bound x 128 ltac:(lia)).
  pose proof (Z.mod_pos_bound (x/128) 4 ltac:(lia)).
  change 512 with (128*4)%Z in *. rewrite (Z.rem_mul_r x 128 4) in * by lia.
  repeat match goal with |-context[Z.eqb ?u ?v]=>destruct (Z.eqb_spec u v) end;cbn [negb orb andb];lia.
Qed.

Lemma odd8 k (p:Z.of_nat k mod 2=1) : drops k 138 8 (DepthWords.charge (Z.of_nat k) 8).
Proof.
  pose proof (on_odd k p) as f.
  pose proof (degree3 _ _ _ _ 8 f ltac:(lia)) as up.
  pose proof (degree3 _ _ _ _ 9 f ltac:(lia)) as left.
  assert (par:(bits 1|Z.of_nat k-443)) by
    (apply WordLifts.mod_equal;change (bits 1) with 2;rewrite p;reflexivity).
  pose proof (other k 8 443 9 2 ltac:(lia) ltac:(lia) par ltac:(lia) ltac:(lia) right_odd_8) as right.
  exact (pack k 8 _ _ _ ltac:(lia) up left right (pay_odd_8 _ p)).
Qed.


Lemma pay_odd_9 (x:Z) (e:x mod 2=1) :
  (vote x 512 59 3 1 =
    vote x 1024 59 2 1 + vote x 1024 59 1 0 + DepthWords.charge x 9)%nat.
Proof.
  change (DepthWords.charge x 9) with (if (x mod 2048=?1102) || (x mod 2048=?1614) || (x mod 1024=?571) then 2%nat else O).
  unfold vote.
  pose proof (Z.div_mod x 2 ltac:(lia)).
  pose proof (Z.div_mod x 512 ltac:(lia)).
  pose proof (Z.mod_pos_bound x 512 ltac:(lia)).
  pose proof (Z.mod_pos_bound (x/512) 2 ltac:(lia)).
  change 1024 with (512*2)%Z in *. rewrite (Z.rem_mul_r x 512 2) in * by lia.
  pose proof (Z.div_mod x 2048 ltac:(lia)).
  pose proof (Z.mod_pos_bound x 2048 ltac:(lia)).
  repeat match goal with |-context[Z.eqb ?u ?v]=>destruct (Z.eqb_spec u v) end;cbn [negb orb andb];lia.
Qed.

Lemma odd9 k (p:Z.of_nat k mod 2=1) : drops k 138 9 (DepthWords.charge (Z.of_nat k) 9).
Proof.
  pose proof (on_odd k p) as f.
  pose proof (degree3 _ _ _ _ 9 f ltac:(lia)) as up.
  pose proof (degree2 _ _ _ _ 10 f ltac:(lia)) as left.
  assert (par:(bits 1|Z.of_nat k-59)) by
    (apply WordLifts.mod_equal;change (bits 1) with 2;rewrite p;reflexivity).
  pose proof (other k 9 59 10 1 ltac:(lia) ltac:(lia) par ltac:(lia) ltac:(lia) right_odd_9) as right.
  exact (pack k 9 _ _ _ ltac:(lia) up left right (pay_odd_9 _ p)).
Qed.


Lemma pay_odd_72 (x:Z) (e:x mod 2=1) :
  (vote x 4722366482869645213696 1745151667409802762299 2 1 =
    vote x 4722366482869645213696 1745151667409802762299 0 1 + vote x 18889465931478580854784 11189884633149093189691 2 0 + DepthWords.charge x 72)%nat.
Proof.
  change (DepthWords.charge x 72) with (if (x mod 4722366482869645213696=?1745151667409802762299) && negb (x mod 18889465931478580854784=?11189884633149093189691) then 2%nat else O).
  unfold vote.
  pose proof (Z.div_mod x 2 ltac:(lia)).
  pose proof (Z.div_mod x 4722366482869645213696 ltac:(lia)).
  pose proof (Z.mod_pos_bound x 4722366482869645213696 ltac:(lia)).
  pose proof (Z.mod_pos_bound (x/4722366482869645213696) 4 ltac:(lia)).
  change 18889465931478580854784 with (4722366482869645213696*4)%Z in *. rewrite (Z.rem_mul_r x 4722366482869645213696 4) in * by lia.
  repeat match goal with |-context[Z.eqb ?u ?v]=>destruct (Z.eqb_spec u v) end;cbn [negb orb andb];lia.
Qed.

Lemma odd72 k (p:Z.of_nat k mod 2=1) : drops k 138 72 (DepthWords.charge (Z.of_nat k) 72).
Proof.
  pose proof (on_odd k p) as f.
  pose proof (degree2 _ _ _ _ 72 f ltac:(lia)) as up.
  pose proof (degree0 _ _ _ _ f) as left.
  assert (par:(bits 1|Z.of_nat k-oddRef)) by
    (apply WordLifts.mod_equal;change (bits 1) with 2;rewrite p;reflexivity).
  pose proof (other k 72 oddRef 74 2 ltac:(vm_compute;discriminate) ltac:(lia) par ltac:(lia) ltac:(lia) right_odd_72) as right.
  exact (pack k 72 _ _ _ ltac:(lia) up left right (pay_odd_72 _ p)).
Qed.
