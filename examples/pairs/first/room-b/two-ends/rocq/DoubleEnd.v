From Stdlib Require Import Arith PeanoNat Lia.
Require Import TightPair.

Definition eqN (a b : nat) := a = b.
Definition ltN (a b : nat) := a < b.
Definition leN (a b : nat) := a <= b.
Definition iffP (a b : Prop) := a <-> b.
Definition implies (a b : Prop) := a -> b.
Definition both (a b : Prop) := a /\ b.
Definition allN (f : nat -> Prop) := forall i, f i.
Definition someN (f : nat -> Prop) := exists i, f i.
Definition plusN (a b : nat) := a+b.
Definition minusN (a b : nat) := a-b.
Definition timesN (a b : nat) := a*b.
Definition nextN (a : nat) := S a.
Definition beforeN (a : nat) := Nat.pred a.
Definition smaller := Nat.min.
Definition larger := Nat.max.
Definition power e := 2^e.
Definition isOdd t := exists k, t=2*k+1.
Definition oldWidth m := m-(3*Nat.log2 m+10).
Definition levelOf := Nat.log2.

Definition Amount : nat -> nat -> nat :=
fun m r => larger (minusN m (timesN 3 (plusN r 3)))
  (smaller (minusN m (timesN 3 (plusN r 2))) (minusN (power (nextN r)) (nextN m)))
.

Definition Limit : nat -> nat :=
fun m => Amount m (levelOf m)
.

Definition Base : nat -> nat -> nat :=
fun m t => timesN (power m) t
.

Definition Allowed : nat -> Prop :=
fun n => someN (fun w => someN (fun e => someN (fun g => someN (fun u =>
  both (leN 91 w) (both (fits w e g)
    (both (leN u (power e)) (eqN n (Base w u))))))))
.

Definition InteriorLaw : Prop :=
allN (fun m => allN (fun e => allN (fun g => allN (fun t =>
  implies (fits m e g) (implies (ltN t (power e)) (twin (Base m t)))))))
.

Definition WidthLaw : Prop :=
allN (fun m => allN (fun e => implies (leN 91 m)
  (iffP (someN (fun g => fits m e g)) (leN e (Limit m)))))
.

Definition GainLaw : Prop :=
allN (fun m => implies (leN 91 m)
  (both (leN (nextN (oldWidth m)) (Limit m)) (leN (Limit m) (plusN (oldWidth m) 4))))
.

Definition TurnLaw : Prop :=
allN (fun r => implies (leN 7 r)
  (both (eqN (Limit (power r)) (plusN (oldWidth (power r)) 4))
        (eqN (Limit (power r)) (nextN (Limit (beforeN (power r)))))))
.

Definition OriginalLaw : Prop :=
allN (fun m => allN (fun t => implies (leN 91 m)
  (implies (leN t (power (oldWidth m))) (twin (Base m t)))))
.

Definition WiderLaw : Prop :=
allN (fun m => allN (fun t => implies (leN 91 m)
  (implies (leN t (power (Limit m))) (twin (Base m t)))))
.

Definition OddLaw : Prop :=
allN (fun m => allN (fun t => implies (leN 91 m) (implies (isOdd t)
  (iffP (Allowed (Base m t)) (leN t (power (Limit m)))))))
.

Definition PrefixLaw : Prop :=
allN (fun m => allN (fun q => implies (leN 91 m)
  (iffP (allN (fun t => implies (leN t q) (Allowed (Base m t))))
        (leN q (power (Limit m))))))
.

Definition ApplyLaw : Prop :=
allN (fun n => implies (Allowed n) (twin n))
.

Theorem interior_law : InteriorLaw.
Proof. exact interior. Qed.

Lemma ample r : 7<=r ->
  (r+6)*(r+7)+2*(r+6)<2*2^r /\ 6*(r+3)<2^r.
Proof.
  intro hr. induction hr as [|r _ [a b]].
  - split; cbn; lia.
  - rewrite Nat.pow_succ_r'. split;nia.
Qed.

Lemma room m (late:91<=m) :
  let r:=Nat.log2 m in
  depth (r+3)<m /\ 6*(r+3)<m /\ 4*m<2^(r+3).
Proof.
  pose proof (Nat.log2_spec m ltac:(lia)) as [lo top].
  assert (start:6<=Nat.log2 m).
  { change (Nat.log2 64 <= Nat.log2 m). apply Nat.log2_le_mono. lia. }
  set (r:=Nat.log2 m) in *.
  assert (cap:4*m < 2^(r+3)).
  { rewrite Nat.pow_add_r. change (4*m<2^r*8).
    rewrite Nat.pow_succ_r' in top;lia. }
  destruct (Nat.eq_dec r 6) as [eq|ne].
  - subst r. rewrite eq in *. change (90<m /\ 54<m /\ 4*m<2^(6+3)). lia.
  - destruct (ample r ltac:(lia)) as [a b]. unfold depth.
    replace (r+3+3) with (r+6) by lia. replace (r+3+4) with (r+7) by lia.
    pose proof (Nat.div_mod ((r+6)*(r+7)) 2 ltac:(lia)). lia.
Qed.

Ltac open_amount := unfold Limit, Amount, larger, smaller, timesN, plusN,
                           minusN, power, nextN, levelOf.

Theorem width_law : WidthLaw.
Proof.
  unfold WidthLaw, allN, iffP, implies, leN, someN.
  intros m e late.
  pose proof (room m late) as [height [low cap]].
  pose proof (Nat.log2_spec m ltac:(lia)) as [lo top].
  open_amount. set (r:=Nat.log2 m) in *.
  assert (twice:2^(r+2)=2^(S r)*2) by (replace (r+2) with (S (S r)) by lia;
    rewrite (Nat.pow_succ_r' 2 (S r));lia).
  split.
  - intros [g [_ [_ [_ [cost space]]]]].
    assert (ge:S r<g).
    { apply (proj2 (Nat.pow_lt_mono_r_iff 2 _ _ ltac:(lia))).
      rewrite Nat.pow_succ_r';lia. }
    destruct (Nat.eq_dec g (r+2));[subst g|]; lia.
  - intro bound.
    destruct (Nat.le_gt_cases (e+3*(r+3)) m) as [fit|large].
    + exists (r+3). unfold fits;lia.
    + exists (r+2). unfold fits.
      assert (smaller_depth: depth (r+2)<=depth (r+3)) by
        (unfold depth; apply Nat.add_le_mono; [apply Nat.Div0.div_le_mono; apply Nat.mul_le_mono|]; lia).
      lia.
Qed.

Theorem gain_law : GainLaw.
Proof.
  unfold GainLaw, allN, leN, implies, both, oldWidth.
  intros m late. pose proof (room m late) as [_ [low _]].
  open_amount. lia.
Qed.

Theorem turn_law : TurnLaw.
Proof.
  unfold TurnLaw, allN, leN, implies, both, eqN, oldWidth, beforeN.
  intros r late. open_amount.
  rewrite Nat.log2_pow2 by lia. rewrite Nat.log2_pred_pow2 by lia.
  destruct (ample r late) as [_ low].
  replace (S (Nat.pred r)) with r by lia.
  rewrite Nat.pow_succ_r'. lia.
Qed.

Lemma positive_limit m (late:91<=m) : 0<Limit m.
Proof.
  pose proof (gain_law m late) as [atleast _].
  unfold leN,nextN in atleast; lia.
Qed.

Theorem wider_law : WiderLaw.
Proof.
  unfold WiderLaw, allN, implies, leN, Base, timesN, power.
  intros m t late fit.
  destruct (Nat.lt_eq_cases t (2^Limit m)) as [cases _].
  destruct (cases fit) as [small|eq].
  - destruct (proj2 (width_law m (Limit m) late) (Nat.le_refl _)) as [g plan].
    exact (interior_law m _ g t plan small).
  - subst t. rewrite <- Nat.pow_add_r.
    set (n:=m+Limit m).
    assert (late2:91<=n) by (unfold n;lia).
    destruct (proj2 (width_law n (Limit n) late2) (Nat.le_refl _)) as [g plan].
    pose proof (interior_law n _ g 1 plan
      (Nat.pow_gt_1 2 (Limit n) ltac:(lia) (Nat.neq_sym _ _ (Nat.lt_neq _ _ (positive_limit n late2))))) as done.
    unfold Base,timesN,power in done. rewrite Nat.mul_1_r in done. exact done.
Qed.

Theorem original_law : OriginalLaw.
Proof.
  unfold OriginalLaw, allN, implies, power, leN.
  intros m t late fit. apply wider_law; [exact late|].
  unfold leN,power. pose proof (gain_law m late) as [atleast _].
  unfold leN,nextN in atleast.
  eapply Nat.le_trans; [exact fit|apply Nat.pow_le_mono_r;lia].
Qed.

Lemma holds m t (late:91<=m) (inside:t<=2^Limit m) : Allowed (Base m t).
Proof.
  destruct (proj2 (width_law m (Limit m) late) (Nat.le_refl _)) as [g plan].
  exists m,(Limit m),g,t. exact (conj late (conj plan (conj inside eq_refl))).
Qed.

Theorem odd_law : OddLaw.
Proof.
  unfold OddLaw, allN, implies, isOdd, iffP, leN, power.
  intros m t late [v hv]. split; [|apply holds; exact late].
  intros [w [e [g [u [_ [plan [stop eq]]]]]]].
  unfold eqN,Base,timesN,power in eq. unfold leN,power in stop.
  assert (earlier:w<=m).
  { destruct (Nat.le_gt_cases w m) as [ok|large];[exact ok|].
    replace w with (m+S (w-m-1)) in eq by lia.
    rewrite Nat.pow_add_r,Nat.pow_succ_r' in eq.
    rewrite <- Nat.mul_assoc in eq.
    apply (proj1 (Nat.mul_cancel_l t _ _ (Nat.pow_nonzero 2 m ltac:(lia)))) in eq.
    rewrite <- Nat.mul_assoc in eq. lia. }
  destruct (Nat.le_gt_cases t (2^Limit m)) as [ok|large]; [exact ok|].
  assert (longer:m+Limit m<w+e).
  { apply (proj2 (Nat.pow_lt_mono_r_iff 2 _ _ ltac:(lia))).
    rewrite !Nat.pow_add_r.
    eapply Nat.lt_le_trans with (m:=2^m*t).
    - apply Nat.mul_lt_mono_pos_l; [apply positive|assumption].
    - rewrite eq. apply Nat.mul_le_mono_l; assumption. }
  assert (up:fits m (S (Limit m)) g) by (unfold fits in *; lia).
  pose proof (proj1 (width_law m _ late) (ex_intro _ g up)) as less.
  unfold leN in less;lia.
Qed.

Theorem prefix_law : PrefixLaw.
Proof.
  unfold PrefixLaw, allN, implies, leN, power, iffP.
  intros m q late. split.
  - intro all. destruct (Nat.le_gt_cases q (2^Limit m)); [assumption|].
    assert (odd:isOdd (2^Limit m+1)).
    { exists (2^(Limit m-1)). pose proof (positive_limit m late).
      rewrite <- Nat.pow_succ_r'. replace (S (Limit m-1)) with (Limit m) by lia.
      reflexivity. }
    pose proof (proj1 (odd_law m _ late odd) (all (2^Limit m+1) ltac:(lia))) as less.
    unfold leN,power in less;lia.
  - intros bound t fit. apply holds;lia.
Qed.

Theorem apply_law : ApplyLaw.
Proof.
  intros n [w [e [g [u [late [plan [stop eq]]]]]]].
  unfold eqN in eq. rewrite eq.
  pose proof (proj1 (width_law w e late) (ex_intro _ g plan)) as le.
  apply wider_law; [exact late|].
  unfold leN, power in *.
  eapply Nat.le_trans; [exact stop|apply Nat.pow_le_mono_r;lia].
Qed.
