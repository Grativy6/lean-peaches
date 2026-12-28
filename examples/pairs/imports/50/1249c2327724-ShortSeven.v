(* Transfer through integer representatives of the partial sums.
   The common denominator is 2^debt times an odd integer. The model
   records the two local estimates needed from the root calculation. *)
From Stdlib Require Import Arith PeanoNat ZArith Lia.
Require Import DialTable QuotientTen AnyPrecision.
Open Scope Z_scope.

Definition edge (m:nat) := (5*m+7)%nat.
Definition stop m := (2*m+5+2*Nat.log2 (edge m))%nat.
Definition L m := scale (m-2).

Definition packet m u (S:nat->Z) debt :=
  exists q D tail,
    Z.Odd D /\ (scale (m+8)|q) /\
    (scale (debt+4*m+20) |
       q*S (edge m) - (scale debt*D)*(4096*L m^2*cost (L m) u tail)) /\
    (forall i, (stop m<=i<edge m)%nat ->
       (scale (debt+(m+(i+1)-2*Nat.log2 (edge m))) | S (i+1)%nat-S i)).

Definition rejects m u j r :=
  forall S debt, packet m u S debt -> ~ (scale (debt+r) | S j).

Lemma edge_small m (late:(28<=m)%nat) : (5*m+7<2^m)%nat.
Proof.
  induction late; [|rewrite Nat.pow_succ_r';lia].
  assert (147 < 2^8)%nat by (cbn;lia).
  apply Nat.lt_le_trans with (2^8)%nat;[assumption|apply Nat.pow_le_mono_r;lia].
Qed.

Lemma small m (late:(28<=m)%nat) : (stop m<edge m)%nat.
Proof.
  assert (g:(Nat.log2 (edge m)<m)%nat).
  { apply (proj2 (Nat.pow_lt_mono_r_iff 2 _ _ ltac:(lia))).
    pose proof (Nat.log2_spec (edge m) ltac:(unfold edge;lia)).
    pose proof (edge_small m late). unfold edge in *;lia. }
  unfold stop. unfold edge in *;lia.
Qed.

Lemma odd_cancel v d z (odd:Z.Odd d) (hit:(scale v|d*z)) : (scale v|z).
Proof.
  revert z hit. induction v as [|v ih]; intros z hit.
  - change (1|z);apply Z.divide_1_l.
  - rewrite next in hit. destruct hit as [y eq]. destruct odd as [b eb].
    set (s:=y*scale v-b*z).
    assert (tw:z=2*s).
    { unfold s. rewrite eb in eq;nia. }
    assert (split:(scale v|d*s)).
    { exists y. rewrite tw in eq;nia. }
    destruct (ih s split) as [w ew]. exists w. rewrite next,tw,ew;ring.
Qed.

Lemma to_charge m u S debt (late:(28<=m)%nat)
    (info:packet m u S debt) (high:(scale (debt+(3*m+6))|S (edge m))) :
    exists tail, (L m^2*1024|cost (L m) u tail).
Proof.
  destruct info as [q [D [t [odd [hq [est _]]]]]].
  set (B:=scale debt*4096*L m^2).
  assert (fee:scale (debt+4*m+14)=B*scale (2*m+6)).
  { unfold B,L. replace 4096 with (scale 12) by reflexivity.
    rewrite Z.pow_2_r,<-!add_scale. f_equal;lia. }
  assert (paid:(scale (debt+4*m+14) |
    (scale debt*D)*(4096*L m^2*cost (L m) u t))).
  { assert (top:(scale (debt+4*m+14) | q*S (edge m))).
    { destruct hq as [a qa]. destruct high as [b hb]. exists (a*b).
      replace (debt+4*m+14)%nat with ((m+8)+(debt+(3*m+6)))%nat by lia.
      rewrite qa,hb,(add_scale (m+8) (debt+(3*m+6))). ring. }
    pose proof (Z.divide_trans (scale (debt+4*m+14)) (scale (debt+4*m+20)) _
       (earlier (debt+4*m+14) (debt+4*m+20) ltac:(lia)) est) as diff.
    replace (scale debt*D*(4096*L m^2*cost (L m) u t)) with
      (q*S (edge m)-(q*S (edge m)-scale debt*D*(4096*L m^2*cost (L m) u t))) by ring.
    apply Z.divide_sub_r;[assumption|exact diff]. }
  assert (cancel_B:(scale (2*m+6) | D*cost (L m) u t)).
  { rewrite fee in paid. destruct paid as [w hw]. exists w.
    assert (nz:B<>0).
    { unfold B,L. pose proof (grows (m-2)). pose proof (grows debt). nia. }
    apply (Z.mul_reg_l _ _ B nz).
    replace (B*(w*scale (2*m+6))) with (w*(B*scale (2*m+6))) by ring.
    rewrite <-hw. unfold B;ring. }
  exists t.
  replace (L m^2*1024) with (scale (2*m+6)).
  - apply (odd_cancel _ D _ odd cancel_B).
  - unfold L. replace 1024 with (scale 10) by reflexivity.
    rewrite Z.pow_2_r,<-!add_scale. f_equal;lia.
Qed.

Theorem shorter m u j (late:(28<=m)%nat) (pos:0<u) (short:15*u<L m)
    (within:(stop m<=j<=edge m)%nat) : rejects m u j (3*m+6)%nat.
Proof.
  intros S debt info price.
  assert (reach:forall k, (j<=k<=edge m)%nat -> (scale (debt+(3*m+6))|S k)).
  { destruct info as [q [D [t [_ [_ [_ tails]]]]]].
    intros k [after before]. induction after as [|i ji ih];[exact price|].
    specialize (tails i ltac:(lia)).
    replace (S (Datatypes.S i)) with ((S (i+1)%nat-S i)+S i)
      by (replace (i+1)%nat with (Datatypes.S i) by lia;ring).
    apply Z.divide_add_r;[|apply ih;lia].
    eapply Z.divide_trans;[|exact tails]. apply earlier. unfold stop in within;lia. }
  destruct (to_charge m u S debt late info (reach (edge m) ltac:(lia))) as [t ht].
  apply (no_charge (m-2)%nat u t ltac:(lia) pos short ht).
Qed.
