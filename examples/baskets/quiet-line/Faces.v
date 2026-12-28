From Stdlib Require Import Arith Bool List Lia.
Require Import RunNames Retired CompleteTable Keep Window.
Import ListNotations.

Definition Source : Ledger -> Seen -> nat -> Prop :=
fun l x u => has (post empty zero l) x u
.

Definition Slack : nat -> Seen -> nat -> Seen -> nat -> nat :=
fun n x u y v => subN (addN v (gap n x y)) u
.

Definition Outside : nat -> Seen -> Seen -> Seen -> nat :=
fun n x y s => addN (gap n (Meet x y) s) (gap n s (Join x y))
.

Definition Price : nat -> Seen -> nat -> Seen -> nat -> Seen -> nat :=
fun n x u y v s => addN (Slack n x u y v) (Outside n x y s)
.

Definition PairAt : nat -> Ledger -> Seen -> nat -> Prop :=
fun n l s k => someSeen (fun x => someN (fun u => someSeen (fun y => someN (fun v =>
  both (Source l x u) (both (Source l y v) (leN (Price n x u y v s) k))))))
.

Definition Pinned : nat -> Ledger -> Seen -> Prop :=
fun n l s => someSeen (fun x => someN (fun u => someSeen (fun y => someN (fun v =>
  both (Source l x u) (both (Source l y v)
    (both (eqN u (addN v (gap n x y))) (eqN (Outside n x y s) zero)))))))
.

Definition FaceLaw : Prop :=
allN (fun n => allSeen (fun x => allSeen (fun y => allSeen (fun s =>
  eqN (addN (gap n x s) (gap n s y)) (addN (gap n x y) (Outside n x y s))))))
.

Definition WitnessLaw : Prop :=
allN (fun n => allLedger (fun l => implies (Extends n l)
  (allSeen (fun s => someSeen (fun x => someN (fun u => someSeen (fun y => someN (fun v =>
    both (Source l x u) (both (Source l y v)
      (both (eqN u (addN (lower n l s) (gap n x s)))
        (both (eqN (upper n l s) (addN v (gap n s y)))
          (eqN (Width n l s) (Price n x u y v s)))))))))))))
.

Definition TwoRowsLaw : Prop :=
allN (fun n => allLedger (fun l => implies (Extends n l)
  (allSeen (fun s => allN (fun k => iffP (leN (Width n l s) k) (PairAt n l s k))))))
.

Definition FaceFixLaw : Prop :=
allN (fun n => allLedger (fun l => implies (Extends n l)
  (allSeen (fun s => iffP (eqN (lower n l s) (upper n l s)) (Pinned n l s)))))
.

Definition CoverLaw : Prop :=
allN (fun n => allLedger (fun l => implies (Extends n l)
  (allN (fun p => allN (fun q => allN (fun w => iffP (CanPause n l p q w)
    (allSeen (fun s => PairAt n l s (addN (addN p q) w)))))))))
.

Definition GuardLaw : Prop :=
allN (fun n => allLedger (fun l => implies (Extends n l)
  (allSeen (fun s => allN (fun r => iffP (AnyAt n l l s r) (PairAt n l s r))))))
.

Definition LeftRow : Ledger :=
post (singleton zero) one noRows
.

Definition RightRow : Ledger :=
post (singleton one) zero noRows
.

Definition TogetherRows : Ledger :=
post (singleton zero) one RightRow
.

Definition SharpLaw : Prop :=
both (Extends two TogetherRows)
  (both (eqN (Width two TogetherRows firstTwo) zero)
    (both (eqN (Width two LeftRow firstTwo) one)
      (eqN (Width two RightRow firstTwo) one)))
.

Theorem face_law : FaceLaw.
Proof.
  intros n x y s. unfold eqN,Outside,addN,gap,Meet,Join,andB,orB. induction n.
  - reflexivity.
  - cbn [count]. destruct (x n),(y n),(s n); cbn [andb negb orb]; lia.
Qed.

Lemma source_value n l a x u (c : Completion n l a) (h : Source l x u) : a x=u.
Proof.
  destruct h as [e|old].
  - inversion e; subst. exact (proj1 (proj1 (rule_law n a) (proj2 c))).
  - exact (proj1 c _ _ old).
Qed.

Lemma gap0 n s : gap n empty s=0 /\ gap n s empty=count n s.
Proof.
  unfold gap,empty. induction n. split; reflexivity.
  cbn [count]. destruct IHn as [a b]. rewrite a,b. destruct (s n); split; reflexivity.
Qed.

Lemma hitsBottom n l s : exists x u, Source l x u /\ u=lower n l s+gap n x s.
Proof.
  induction l as [|[x u] l ih].
  - exists empty,0. split. now left. rewrite (proj1 (gap0 n s)). reflexivity.
  - cbn [lower]. destruct (Nat.lt_ge_cases (lower n l s) (u-gap n x s)).
    + exists x,u. split. right. now left. lia.
    + destruct ih as [y [v [m e]]]. exists y,v. split. 2:lia.
      destruct m as [r|r]. now left. right; now right.
Qed.

Lemma hitsTop n l s : exists y v, Source l y v /\ upper n l s=v+gap n s y.
Proof.
  induction l as [|[x u] l ih].
  - exists empty,0. split. now left. rewrite (proj2 (gap0 n s)). reflexivity.
  - cbn [upper]. destruct (Nat.lt_ge_cases (u+gap n s x) (upper n l s)).
    + exists x,u. split. right. now left. lia.
    + destruct ih as [y [v [m e]]]. exists y,v. split. 2:lia.
      destruct m as [r|r]. now left. right; now right.
Qed.

Lemma anchors n u v l x y (ok : Extends n l) (r : Source l x u) (t : Source l y v) s :
    u <= v + gap n x y /\ u <= lower n l s + gap n x s /\ upper n l s <= v + gap n s y.
Proof.
  destruct (whole n l ok) as [a b].
  pose proof (proj2 (proj1 (rule_law _ _) (proj2 a))) as lo.
  pose proof (proj2 (proj1 (rule_law _ _) (proj2 b))) as hi.
  pose proof (lo x y) as h. pose proof (lo x s) as j. pose proof (hi s y) as k.
  rewrite (source_value _ _ _ _ _ a r), (source_value _ _ _ _ _ a t) in h.
  rewrite (source_value _ _ _ _ _ a r) in j.
  cbv beta in k. rewrite (source_value _ _ _ _ _ b t) in k.
  exact (conj h (conj j k)).
Qed.

Theorem witness_law : WitnessLaw.
Proof.
  intros n l ok s.
  destruct (hitsBottom n l s) as [x [u [r i]]].
  destruct (hitsTop n l s) as [y [v [t j]]].
  exists x,u,y,v. split. assumption. split. assumption. split. exact i. split. exact j.
  pose proof (proj1 (anchors _ _ _ _ _ _ ok r t s)) as a.
  pose proof (face_law n x y s) as h.
  unfold eqN,Width,Price,Slack,subN,addN in h |- *. lia.
Qed.

Theorem two_rows_law : TwoRowsLaw.
Proof.
  intros n l ok s k. split.
  - intro lim.
    destruct (witness_law n l ok s) as [x [u [y [v [r [t [_ [_ e]]]]]]]].
    exists x,u,y,v. split. assumption. split. assumption. unfold eqN in e. now rewrite <- e.
  - intros [x [u [y [v [r [t e]]]]]].
    destruct (anchors _ _ _ _ _ _ ok r t s) as [a [b c]].
    pose proof (face_law n x y s) as h. unfold eqN,addN in h.
    unfold leN,Price,Width,Slack,subN,addN in e |- *. lia.
Qed.

Theorem face_fix_law : FaceFixLaw.
Proof.
  intros n l ok s. split.
  - intro fixed.
    destruct (witness_law n l ok s) as [x [u [y [v [r [t [_ [_ e]]]]]]]].
    pose proof (proj1 (anchors _ _ _ _ _ _ ok r t s)).
    exists x,u,y,v. split. assumption. split. assumption.
    unfold eqN,Width,Price,Slack,subN,addN in e,fixed.
    split; unfold eqN,addN,zero; lia.
  - intros [x [u [y [v [r [t [e d]]]]]]].
    destruct (anchors _ _ _ _ _ _ ok r t s) as [_ [b c]].
    pose proof (face_law n x y s) as h.
    pose proof (proj2 (squeeze _ _ _ (proj1 (whole _ _ ok)) s)).
    unfold eqN,addN,zero in h,e,d |- *. lia.
Qed.

Theorem cover_law : CoverLaw.
Proof.
  intros n l ok p q w. unfold iffP.
  rewrite (trade_law n l ok p q w). split; intros h s.
  - exact (proj1 (two_rows_law n l ok s _) (h s)).
  - exact (proj2 (two_rows_law n l ok s _) (h s)).
Qed.

Theorem guard_law : GuardLaw.
Proof.
  intros n l ok s r. exact (iff_trans (width_law n l ok s r) (two_rows_law n l ok s r)).
Qed.

Theorem sharp_law : SharpLaw.
Proof.
  split.
  - apply (proj2 (CompleteTable.exact_law _ _)).
    intros x u [e|[e|bad]]; try contradiction; inversion e; subst;
      split; try (vm_compute;lia); intros y v [f|[f|bad]]; try contradiction;
      inversion f; subst; vm_compute;lia.
  - repeat split;reflexivity.
Qed.
Definition mini : Seen -> nat -> Seen -> nat -> Ledger :=
fun x u y v => post x u (post y v noRows)
.

Definition ReceiptLaw : Prop :=
allN (fun n => allLedger (fun l => implies (Extends n l)
  (allSeen (fun s => someSeen (fun x => someN (fun u => someSeen (fun y => someN (fun v =>
     both (Source l x u) (both (Source l y v)
       (both (Extends n (mini x u y v))
         (both (eqN (lower n (mini x u y v) s) (lower n l s))
               (eqN (upper n (mini x u y v) s) (upper n l s)))))))))))))
.

Theorem receipt_law : ReceiptLaw.
Proof.
  intros n l ok s.
  destruct (witness_law n l ok s) as [x [u [y [v [r [t [ex [ey _]]]]]]]].
  assert (carry : forall a, Completion n l a -> Completion n (mini x u y v) a).
  { intros a h. split. 2:exact (proj2 h).
    intros i g [z|[z|bad]]; try contradiction; inversion z; subst.
    - exact (source_value _ _ _ _ _ h r).
    - exact (source_value _ _ _ _ _ h t). }
  pose proof (carry _ (proj1 (whole _ _ ok))) as small.
  pose proof (carry _ (proj2 (whole _ _ ok))) as large.
  assert (good : Extends n (mini x u y v)) by (exists (lower n l); assumption).
  assert (rx : Source (mini x u y v) x u) by (right; now left).
  assert (ty : Source (mini x u y v) y v) by (right;right;now left).
  destruct (anchors _ _ _ _ _ _ good rx ty s) as [_ [b c]].
  pose proof (proj1 (squeeze _ _ _ small s)) as lo.
  pose proof (proj2 (squeeze _ _ _ large s)) as hi.
  exists x,u,y,v. split. assumption. split. assumption. split. assumption.
  unfold eqN,addN in ex,ey. split; unfold eqN;lia.
Qed.
