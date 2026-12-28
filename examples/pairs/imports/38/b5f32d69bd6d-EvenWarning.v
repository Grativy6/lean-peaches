(* The warning semantics are the same as in #106. The algebraic input
   describes multiplication tables and exact products, before parity.
   Both height jumps and all reasoning after that input are proved here. *)
From Stdlib Require Import Arith PeanoNat ZArith Lia List.
Require Import PolynomialRows SplitRows HeightSteps NarrowSteps StepsAtThree TwoCounters.
Require RowScale OddArithmetic ShortPrice.
Import ListNotations.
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

Definition input k h q g :=
  forall n b, h<=b -> RowScale.ways n k=2^b -> collision q (Z.of_nat g).

Lemma use_table k h q g (bound:2<=q) (scale:g=1 \/ g=2)
    (obs:input k h q g) (stage:forall n, later k n -> hit n k -> (bits h<=total k n)%Z)
    n : warning n k <-> n=2*k+1.
Proof.
  rewrite power_rule. split.
  - intro paid. pose proof (proj1 (ShortPrice.half_count n k paid)) as low.
    destruct (Nat.eq_dec n (2*k+1));[assumption|exfalso].
    pose proof (stage n ltac:(unfold later;lia) paid) as full.
    destruct paid as [_ [b val]].
    apply (TwoCounters.impossible q (Z.of_nat g) bound ltac:(lia)).
    apply (obs n b);[|exact val].
    unfold total in full. rewrite val in full. unfold OddArithmetic.power in full.
    rewrite Nat2Z.inj_pow in full.
    change (2^Z.of_nat h<=2^Z.of_nat b)%Z in full.
    apply (proj2 (Z.pow_le_mono_r_iff 2 (Z.of_nat h) (Z.of_nat b)
        ltac:(lia) ltac:(lia))) in full;lia.
  - intros ->. apply RowScale.halfway.
Qed.

Theorem ten (obs:input 10 96 15 1) n : warning n 10 <-> n=21.
Proof. exact (use_table 10 96 15 1 ltac:(lia) (or_introl eq_refl) obs advance10 n). Qed.
Theorem twelve (obs:input 12 415 20 1) n : warning n 12 <-> n=25.
Proof. exact (use_table 12 415 20 1 ltac:(lia) (or_introl eq_refl) obs advance12 n). Qed.
Theorem fourteen (obs:input 14 4098 23 2) n : warning n 14 <-> n=29.
Proof. exact (use_table 14 4098 23 2 ltac:(lia) (or_intror eq_refl) obs advance14 n). Qed.

Definition width n k (extra:bool) :=
  Nat.log2_up (RowScale.ways n k + if andb extra (k <? n) then 1 else 0).

Theorem half k : RowScale.ways (2*k+1) k=2^(2*k) /\
    width (2*k+1) k false=2*k /\ width (2*k+1) k true=2*k+1.
Proof.
  pose proof (RowScale.complement (2*k+1) k k ltac:(lia)) as eq.
  unfold OddArithmetic.power in eq. rewrite Nat.pow_add_r in eq.
  assert (target:RowScale.ways (2*k+1) k=2^(2*k)) by (cbn [Nat.pow] in eq;lia).
  split;[exact target|]. unfold width;rewrite target.
  assert (on:(k <? 2*k+1)=true) by (apply Nat.ltb_lt;lia).
  rewrite on. cbn [andb]. rewrite Nat.add_0_r,Nat.add_1_r.
  rewrite Nat.log2_up_succ_pow2,Nat.log2_up_pow2;lia.
Qed.

Open Scope Z_scope.

(* Concrete column recovered from index 3 with offsets (2,4,1,7,3).
   The finite checker reconstructs these numbers from the original
   eleven pairs of witnesses for each of the twenty rows. *)
Definition hard : list Z := [2365676861791050;2849822973362176;2371211094917120;3133768479014912;2848819981058046;3304467080413184;2934907999354878;1827636183564288;2797944667373570;3049084277489664;2185983487377406;2572529986174974;3543870897913856;3209707422482432;2426666387243008;1901313478623232;2780919949688830;2533530886209536;2869789605232640;3384990196826112].
Definition bottom := nth 19 hard 0.
Definition atWorst (q:nat) := forall x, In x hard -> reads q 2 bottom x.

Lemma regular : forall x,In x hard -> 0<=x /\ (2|x).
Proof.
  assert (ok:forallb (fun x=>andb (0<=?x) (x mod 2 =? 0)) hard=true) by (vm_compute;reflexivity).
  rewrite forallb_forall in ok. intros x h. specialize (ok x h).
  rewrite Bool.andb_true_iff,Z.leb_le,Z.eqb_eq,Z.mod_divide in ok by lia;exact ok.
Qed.

Lemma bottom_price : (bits 22|bottom) /\ ~(bits 23|bottom).
Proof. rewrite <-!Z.mod_divide by apply nonzero;split;vm_compute;[reflexivity|discriminate]. Qed.

Definition tie (q:nat) :=
  exists (x y:nat->nat), ((x 19%nat) mod 2<>(y 19%nat) mod 2)%nat /\
    forall j, (j<20)%nat -> (bits q|
        (if Nat.eqb j 19 then 0 else 2)*(Z.of_nat (x j)-Z.of_nat (y j))+
        nth j hard 0*(Z.of_nat (x 19%nat)-Z.of_nat (y 19%nat))).

Lemma pair (q:nat) (small:(q<=22)%nat) : tie q.
Proof.
  exists (fun j=>if Nat.eqb j 19 then O else Z.to_nat (nth j hard 0 / 2)),
    (fun j=>if Nat.eqb j 19 then 1%nat else O).
  split;[discriminate|]. intros j inside.
  destruct (Nat.eqb_spec j 19) as [->|ne].
  - change (bits q|0*(0-1)+bottom*(0-1)).
    rewrite Z.mul_0_l,Z.add_0_l. apply Z.divide_mul_l.
    apply (lower _ _ _ small);exact (proj1 bottom_price).
  - set (z:=nth j hard 0).
    assert (inc:In z hard) by (apply nth_In;change (j<20)%nat;exact inside).
    destruct (regular z inc) as [pos [b eq]].
    change (bits q|2*(Z.of_nat (Z.to_nat (z/2))-0)+z*(0-1)).
    assert (z/2=b) by (rewrite eq;apply Z.div_mul;lia).
    rewrite Z2Nat.id by lia. replace (2*(z/2-0)+z*(0-1)) with 0 by lia.
    apply Z.divide_0_r.
Qed.

Theorem price q : atWorst q <-> (23<=q)%nat.
Proof.
  split.
  - intro ok. destruct (le_dec 23 q) as [hi|lt];[assumption|exfalso].
    set (z:=nth 0 hard 0).
    assert (inc:In z hard) by (apply nth_In;change (0<20)%nat;lia).
    destruct (regular _ inc) as [pos [b eq]].
    assert (seen:same q 2 bottom z (Z.to_nat b) 0 0 1).
    { unfold same;split.
      - apply Z.divide_mul_l. apply (lower q 22 _ ltac:(lia));exact (proj1 bottom_price).
      - rewrite Z2Nat.id by lia. change (bits q|2*(b-0)+z*(0-1)).
        replace (2*(b-0)+z*(0-1)) with 0 by lia;apply Z.divide_0_r. }
    pose proof (proj2 (ok z inc _ _ _ _ seen)) as e;discriminate.
  - intros hi x inc. apply forward;[lia|right;reflexivity|].
    split;[|right;left;exact (proj2 (regular x inc))].
    intro dv. apply (proj2 bottom_price). exact (lower _ _ _ hi dv).
Qed.
