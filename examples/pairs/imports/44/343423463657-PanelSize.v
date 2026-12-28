(* The smaller common multiple is used with the square-root scale.
   Keep all factorials symbolic. Direct evaluation is unnecessary. *)
From Stdlib Require Import Arith PeanoNat ZArith Lia.
Require ShortPrice RowScale.
Require Import WholeNumbers BitLength StretchAgain TwoScales Metered.
Open Scope nat_scope.

Definition chosen t:=Nat.sqrt t+1.
Definition size A:=2^(2*(10*(16+2*Nat.log2 A+2))).
Definition frame A:=RowScale.common (size A).
Definition panel A:=ShortPrice.fac (size A).

Lemma through i n (pos:0<i) (hi:i<=n) : Nat.divide i (ShortPrice.fac n).
Proof.
  induction hi as [|n big ih].
  - destruct i;[lia|]. cbn [ShortPrice.fac].
    apply Nat.divide_mul_l,Nat.divide_refl.
  - cbn [ShortPrice.fac];apply Nat.divide_mul_r;exact ih.
Qed.

Lemma contained A B (le:A<=B) : frame A<=panel B.
Proof.
  assert (grow:size A<=size B).
  { unfold size. apply Nat.pow_le_mono_r;[lia|].
    pose proof (Nat.log2_le_mono A B);lia. }
  apply Nat.divide_pos_le;[apply ShortPrice.positive|].
  apply RowScale.least. intros i [pos hi]. apply through;lia.
Qed.

Open Scope Z_scope.
Local Abbreviation z := Z.of_nat.
Definition reserve A P := 128*(P+1)*(A*A).
Definition cost A := 2*(128*A)*((128*A)*(16384*A^2)).
Definition supply A := 128^3*(A*A).
Definition required A P := Z.max (Z.max 512 (supply A)) (Z.max (reserve A P) (cost A)).
Definition demand t := required (z (chosen t)) (z (frame (chosen t))).
Definition original t := let B:=(t+1)%nat in
    512+supply (z B)+reserve (z B) (z (panel B))+cost (z B).
Definition start t := ticket 144 (demand t).

Lemma monotone A B P Q (aa:1<=A<=B) (pp:0<=P<=Q) :
    561<=required A P<=512+supply B+reserve B Q+cost B.
Proof.
  assert (u:1<=A*A<=B*B) by nia.
  assert (x:0<=supply A<=supply B /\ 561<=supply A) by (unfold supply;nia).
  assert (y:0<=reserve A P<=reserve B Q).
  { unfold reserve. split;[nia|]. apply Z.mul_le_mono_nonneg;nia. }
  assert (w:0<=cost A<=cost B).
  { unfold cost. split;[repeat apply Z.mul_nonneg_nonneg;nia|].
    apply Z.mul_le_mono_nonneg;nia. }
  unfold required. lia.
Qed.

Theorem less t : 561<=demand t<=original t.
Proof.
  assert (lim:(chosen t<=t+1)%nat) by (unfold chosen;pose proof (Nat.sqrt_le_lin t);lia).
  pose proof (contained _ _ lim) as cmp.
  apply monotone;[unfold chosen in *;lia|lia].
Qed.

Theorem saving t : start t<=2^(original t/2+4) /\ start t<2^original t.
Proof.
  destruct (less t) as [hi le].
  pose proof (proj2 (dyadic _ hi)) as max.
  assert (cheap:start t<=2^(original t/2+4)).
  { unfold start. eapply Z.le_trans;[exact max|].
    apply Z.pow_le_mono_r;[lia|];pose proof (Z.div_le_mono (demand t) (original t) 2 ltac:(lia) le);lia. }
  split;[exact cheap|].
  eapply Z.le_lt_trans;[exact cheap|].
  apply (proj1 (Z.pow_lt_mono_r_iff 2 _ (original t) ltac:(lia) ltac:(lia))).
  pose proof (Z.div_mod (original t) 2 ltac:(lia)).
  pose proof (Z.mod_pos_bound (original t) 2 ltac:(lia));lia.
Qed.

(* One last bound on the binomial coefficient. k already exceeds
   every size request. The floor on the row length is proved below. *)
Definition high_cost := forall (t k n:nat),
    other k n -> demand t<=z k -> demand t<=bits (z n) ->
    radius (z n)<=z (chosen t)*z k ->
    exists a, 0<=a /\ bound n k a /\ 512*a<=229*(bits (z n)*z k).

Lemma large_square t k n (data:Counts) (panel_cost:high_cost) (early:start t<=z k)
    (hit:other k n) : (z (chosen t)*z k)^2<=z n.
Proof.
  set (K:=z k). set (N:=z n).
  pose proof (proj1 (less t)) as fee.
  destruct (launch K (demand t) fee early) as [wide cap].
  pose proof (general data k n hit) as base. fold N K in base.
  assert (long:2^511<=N) by (unfold broad in base;nia).
  pose proof (long_price data k n hit long) as cost. fold N K in cost.
  pose proof ((proj2 (exactly 144 (demand t) K ltac:(lia) ltac:(lia) ltac:(lia))) early
        N ltac:(lia) cost) as high.
  destruct (Z_le_gt_dec ((z (chosen t)*K)^2) N) as [en|small];[exact en|exfalso].
  assert (smallH:radius N<=z (chosen t)*K).
  { pose proof (Z.sqrt_spec N ltac:(lia)) as h. cbn zeta in h.
    pose proof (Z.sqrt_nonneg N). unfold radius. nia. }
  destruct (panel_cost t k n hit cap high smallH) as [a [pos [ok paid]]].
  fold N K in paid.
  assert (ratio:K^2<241*N) by lia.
  set (b:=(bits N-9)/2).
  pose proof (Z.div_mod (bits N-9) 2 ltac:(lia)).
  pose proof (Z.mod_pos_bound (bits N-9) 2 ltac:(lia)).
  assert (lt:2<=b /\ 229*bits N<512*(b+1)) by (unfold b;lia).
  pose proof (floor_bound k n b a pos ltac:(unfold K in wide;lia) (proj1 lt)
       (second_ratio N K long ltac:(lia) ratio) ok) as size.
  fold K in size. pose proof (proj1 (Z.mul_lt_mono_pos_r K _ _ ltac:(lia)) (proj2 lt)).
  nia.
Qed.

Theorem ready t k n (data:Counts) (last:high_cost) (early:start t<=z k)
    (small:z n<=z t*(z k)^2) : paid n k <-> n=(2*k+1)%nat.
Proof.
  split;[intro hit|intros ->;apply FullBand.warning,RowScale.halfway].
  pose proof (proj1 (less t)) as fee.
  pose proof (proj1 (launch (z k) _ fee early)) as big.
  destruct (Nat.eq_dec n (2*k+1)) as [eq|ne];[assumption|exfalso].
  assert (bad:other k n) by (unfold other;split;[lia|auto]).
  pose proof (large_square t k n data last early bad) as forced.
  pose proof (Nat.sqrt_spec t (Nat.le_0_l _)).
  assert (lo:z t<(z (chosen t))^2) by (unfold chosen;nia).
  rewrite Z.pow_mul_l in forced.
  assert (z t*(z k)^2 < z (chosen t)^2*(z k)^2) by
     (apply Z.mul_lt_mono_pos_r;nia).
  lia.
Qed.

Theorem eventual t (data:Counts) (last:high_cost) :
    exists B:nat, forall k n, (B<=k)%nat -> z n<=z t*(z k)^2 ->
      (paid n k <-> n=(2*k+1)%nat).
Proof.
  exists (Z.to_nat (start t)). intros k n big small.
  apply ready with (t:=t);auto;lia.
Qed.

Theorem fits_box t k n (data:Counts) (last:high_cost) (hit:paid n k) (late:n<>(2*k+1)%nat)
    (small:z n<=z t*(z k)^2) : z k<start t /\ z n<=z t*(start t-1)^2.
Proof.
  assert (below:z k<start t).
  { destruct (Z_lt_ge_dec (z k) (start t));[assumption|].
    exfalso;apply late. apply (proj1 (ready t k n data last ltac:(lia) small));assumption. }
  split;[assumption|]. eapply Z.le_trans;[exact small|].
  apply Z.mul_le_mono_nonneg_l;[lia|].
  apply (proj1 (Z.pow_le_mono_l_iff (z k) (start t-1) 2 ltac:(lia) ltac:(lia) ltac:(lia)));lia.
Qed.
