(* The elementary comparisons are proved again on the Pascal function
   from Room A's #081 coefficients. *)
From Stdlib Require Import PeanoNat Arith ZArith Lia.
Require FlatRoster RatioGap Reference.

Open Scope nat_scope.

Lemma stretch k m n u v (more:v<=u) (pos:0<v) (room:k<=m) (rad:m*u<=n*v) :
    FlatRoster.bin m k*u^k<=FlatRoster.bin n k*v^k.
Proof.
  revert m n room rad. induction k as [|j ih];intros m n room rad.
  - rewrite !FlatRoster.left;apply Nat.le_refl.
  - destruct m;[lia|]. destruct n;[nia|].
    assert (small:m*u<=n*v) by (rewrite !Nat.mul_succ_l in rad;lia).
    pose proof (Nat.mul_le_mono _ _ _ _ rad (ih m n ltac:(lia) small)) as h.
    apply (proj2 (Nat.mul_le_mono_pos_l _ _ (S j) ltac:(lia))).
    rewrite !Nat.mul_assoc,!FlatRoster.count,!Nat.pow_succ_r'.
    replace (S m*FlatRoster.bin m j*(u*u^j)) with
       (S m*u*(FlatRoster.bin m j*u^j)) by ring.
    replace (S n*FlatRoster.bin n j*(v*v^j)) with
       (S n*v*(FlatRoster.bin n j*v^j)) by ring.
    exact h.
Qed.

Lemma six k (enough:20<=k) : 6^k<=RatioGap.ref k.
Proof.
  induction enough as [|k big ih].
  - apply Nat2Z.inj_le. rewrite Nat2Z.inj_pow.
    unfold RatioGap.ref. rewrite <-Reference.exact_coeff. vm_compute;discriminate.
  - rewrite Nat.pow_succ_r'. pose proof (Reference.step k) as h.
    apply (proj2 (Nat.mul_le_mono_pos_l _ _ ((2*k+1)*(2*k+2)) ltac:(nia))).
    rewrite h,Nat.mul_assoc. apply Nat.mul_le_mono;[nia|exact ih].
Qed.

Lemma room_power k n t (pos:0<k) (fit:2^t*k<=n) :
    2^(t*k)<=FlatRoster.bin n k.
Proof.
  pose proof (stretch k k n (2^t) 1 ltac:(pose proof (Nat.pow_nonzero 2 t ltac:(lia));lia)
      ltac:(lia) (Nat.le_refl _) ltac:(nia)) as h.
  rewrite FlatRoster.edge,Nat.pow_1_l,Nat.mul_1_r,Nat.mul_1_l in h.
  rewrite Nat.pow_mul_r;exact h.
Qed.

Lemma wide k n t (big:20<=k) (ge:2<=t) (fit:2^t*k<=n) :
    2^((t+1)*k)<=FlatRoster.bin n k.
Proof.
  assert (enough:3<=2^t).
  { pose proof (Nat.pow_le_mono_r 2 2 t ltac:(lia) ge);cbn in H;lia. }
  pose proof (stretch k (3*k) n (2^t) 3 enough ltac:(lia) ltac:(lia) ltac:(nia)) as h.
  apply (proj2 (Nat.mul_le_mono_pos_r _ _ (3^k) ltac:(pose proof (Nat.pow_nonzero 3 k ltac:(lia));lia))).
  rewrite Nat.pow_mul_r,Nat.pow_add_r,<-Nat.pow_mul_l.
  replace (2^t*2^1*3) with (6*2^t) by (rewrite Nat.pow_1_r;ring).
  rewrite Nat.pow_mul_l. eapply Nat.le_trans;[|exact h].
  apply Nat.mul_le_mono_r;apply six;assumption.
Qed.

Open Scope Z_scope.
Definition bound (n k:nat) a := Z.of_nat (FlatRoster.bin n k)<=2^a.

Lemma floor_bound k n t a (nonneg:0<=a) (big:(20<=k)%nat) (ge:2<=t)
    (fit:2^t*Z.of_nat k<=Z.of_nat n) (cap:bound n k a) :
    (t+1)*Z.of_nat k<=a.
Proof.
  assert (nt:(2^Z.to_nat t*k<=n)%nat).
  { apply Nat2Z.inj_le. rewrite Nat2Z.inj_mul,Nat2Z.inj_pow,Z2Nat.id by lia;exact fit. }
  pose proof (wide k n (Z.to_nat t) big ltac:(lia) nt) as h.
  apply Nat2Z.inj_le in h. rewrite Nat2Z.inj_pow,Nat2Z.inj_mul,Nat2Z.inj_add,Z2Nat.id in h by lia.
  change (2^((t+1)*Z.of_nat k)<=Z.of_nat (FlatRoster.bin n k)) in h.
  unfold bound in cap. pose proof (Z.le_trans _ _ _ h cap) as le.
  apply (proj2 (Z.pow_le_mono_r_iff 2 ((t+1)*Z.of_nat k) a ltac:(lia) nonneg));exact le.
Qed.
