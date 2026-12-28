(* Real consequences of the finite certificate. No decimal estimate is a premise. *)
From Stdlib Require Import Reals Lia Psatz List ZArith Bool.
Require Import SliceBounds.
Import ListNotations.
Open Scope Z_scope.

Lemma fill_ok k i n r : nth_error (fill k (powerBand i)) n = Some r ->
  r = powerBand (n+i).
Proof.
  revert i n. induction k as [|k ih]; intros i [|n] h; try discriminate.
  - injection h. now intros <-.
  - replace (S n + i)%nat with (n + S i)%nat by lia.
    apply ih. exact h.
Qed.

Lemma fetch_ok n : fetch cache n = powerBand n.
Proof.
  unfold fetch. destruct (nth_error cache n) as [p|] eqn:h; [|reflexivity].
  pose proof (fill_ok 909 0 n p h) as eq. now rewrite Nat.add_0_r in eq.
Qed.

Lemma scale_gt : 0 < unitZ.
Proof. reflexivity. Qed.
Lemma low_gt : 0 < lowZ.
Proof. reflexivity. Qed.
Lemma high_gt : 0 < highZ.
Proof. reflexivity. Qed.

Local Opaque unitZ lowZ highZ.

Lemma outward n :
  fst (powerBand (S n)) * unitZ <= fst (powerBand n) * lowZ /\
  snd (powerBand n) * highZ <= snd (powerBand (S n)) * unitZ.
Proof.
  change (fst (advance (powerBand n)) * unitZ <= fst (powerBand n)*lowZ /\
     snd (powerBand n)*highZ <= snd (advance (powerBand n))*unitZ).
  unfold advance. cbn [fst snd].
  set (a:=fst (powerBand n)*lowZ). set (b:=snd (powerBand n)*highZ).
  pose proof scale_gt as pos. pose proof (Z.div_mod a unitZ ltac:(lia)).
  pose proof (Z.div_mod b unitZ ltac:(lia)). pose proof (Z.mod_pos_bound a unitZ pos).
  pose proof (Z.mod_pos_bound b unitZ pos). nia.
Qed.

Lemma nonnegative n : 0 <= fst (powerBand n).
Proof.
  induction n as [|n ih].
  - exact (Z.lt_le_incl _ _ scale_gt).
  - apply Z.div_pos; [apply Z.mul_nonneg_nonneg; [exact ih|exact (Z.lt_le_incl _ _ low_gt)]|exact scale_gt].
Qed.

Open Scope R_scope.
Definition U := IZR unitZ.
Definition tick (r : R) := 0<r /\ 2*r^240=1.

Lemma posU : 0 < U.
Proof. exact (IZR_lt _ _ scale_gt). Qed.

Lemma power_order (a b : R) :
  0 <= b -> 2*a^240 < 2*b^240 -> a <= b.
Proof.
  intros pos lt. apply Rnot_lt_le. intro bad. apply (Rlt_not_le _ _ lt).
  apply Rmult_le_compat_l; [lra|]. apply pow_incr. split; [assumption|now left].
Qed.

Lemma tick_bound r (t : tick r) : IZR lowZ <= U*r /\ U*r <= IZR highZ.
Proof.
  destruct t as [pos ratio].
  assert (num : (2*lowZ^Z.of_nat 240 <? unitZ^Z.of_nat 240)%Z &&
                (unitZ^Z.of_nat 240 <? 2*highZ^Z.of_nat 240)%Z = true)
    by (vm_compute;reflexivity).
  apply andb_true_iff in num as [lo hi].
  apply Z.ltb_lt, IZR_lt in lo, hi.
  assert (powerReal : forall i : Z, IZR (i^Z.of_nat 240) = IZR i ^ 240).
  { intro i. rewrite pow_IZR. reflexivity. }
  rewrite mult_IZR, !powerReal in lo. rewrite mult_IZR, !powerReal in hi.
  assert (eq : 2*(U*r)^240=U^240).
  { rewrite Rpow_mult_distr.
    rewrite Rmult_comm, Rmult_assoc, (Rmult_comm (r^240)), ratio, Rmult_1_r. reflexivity. }
  split; apply power_order.
  - left. exact (Rmult_lt_0_compat _ _ posU pos).
  - rewrite eq. exact lo.
  - left. exact (IZR_lt _ _ high_gt).
  - rewrite eq. exact hi.
Qed.

Lemma decay r (t : tick r) n :
    IZR (fst (powerBand n)) <= U*r^n /\ U*r^n <= IZR (snd (powerBand n)).
Proof.
  induction n as [|n [lo hi]].
  - change (U <= U*1 /\ U*1 <= U). rewrite Rmult_1_r. split; apply Rle_refl.
  - destruct (tick_bound r t) as [lower upper].
    destruct (outward n) as [a b]. apply IZR_le in a,b.
    rewrite !mult_IZR in a,b.
    assert (eq : U*r^(S n)*U = U*r^n*(U*r)).
    { change (U*(r*r^n)*U = U*r^n*(U*r)). ring. }
    split; apply (Rmult_le_reg_r _ _ _ posU); rewrite eq.
    + eapply Rle_trans; [exact a|].
      exact (Rmult_le_compat _ _ _ _ (IZR_le _ _ (nonnegative n))
        (IZR_le _ _ (Z.lt_le_incl _ _ low_gt)) lo lower).
    + eapply Rle_trans; [|exact b].
      apply Rmult_le_compat; try assumption.
      * left. apply Rmult_lt_0_compat; [apply posU|apply pow_lt; exact (proj1 t)].
      * left. apply Rmult_lt_0_compat; [apply posU|exact (proj1 t)].
Qed.
