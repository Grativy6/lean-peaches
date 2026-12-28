From Stdlib Require Import Arith Lia Bool List.
Import ListNotations.
Require Import RunNames.

Definition View := nat -> nat.
Definition Shelf := list nat.
Definition ten := 10.
Definition before (x y:nat) := x <? y.
Definition minus (x y:nat) := x - y.
Definition someN (P:nat->Prop) := exists i, P i.
Definition num (l:Shelf) := length l.
Definition entries (n:nat) := seq 0 n.
Definition get (l:Shelf) (i:nat) := nth i l 0.
Definition keep (l:Shelf) (f:nat->bool) := filter f l.
Definition project (f:View) (l:Shelf) := map f l.
Definition member (l:Shelf) (x:nat) := In x l.
Definition maximum (l:Shelf) := fold_right Nat.max 0 l.
Definition bothList (a b:nat) (l:Shelf) := a::b::l.
Definition emptyList : Shelf := [].
Definition distinct (l:Shelf) := nodup Nat.eq_dec l.
Fixpoint position (l:Shelf) (x:nat) : nat :=
  match l with
  | [] => 0
  | a::r => if Nat.eqb a x then 0 else S (position r x)
  end.
Definition triv (i:nat) := i.
Definition anyone (_i:nat) := 0.

Definition Possible : nat -> View -> View -> nat -> Shelf :=
fun n target seen r => distinct (project target
  (keep (entries n) (fun i => sameN (seen i) r)))
.

Definition Width : nat -> View -> View -> nat :=
fun n target seen => maximum (project
  (fun i => num (Possible n target seen (seen i))) (entries n))
.

Definition Justified : nat -> View -> View -> nat -> nat -> Prop :=
fun n target seen r a => both
  (someN (fun i => both (ltN i n) (eqN (seen i) r)))
  (allN (fun i => implies (ltN i n) (implies (eqN (seen i) r) (eqN (target i) a))))
.

Definition OneAnswer : Shelf -> nat -> Prop :=
fun l a => both (member l a) (allN (fun v => implies (member l v) (eqN v a)))
.

Definition Encode : nat -> View -> View -> View -> nat -> Prop :=
fun n target seen sensor slots => someJoin (fun code =>
  both (Fits n slots (fun i => code (seen i) (sensor i)))
    (Solves n target seen (fun i => code (seen i) (sensor i))))
.

Definition Blind : nat -> View -> View -> View -> nat -> Prop :=
fun n target seen sensor slots => someMap (fun code =>
  both (Fits n slots (fun i => code (sensor i)))
    (Solves n target seen (fun i => code (sensor i))))
.

Definition Color : nat -> View -> View -> View -> View -> Prop :=
fun n target seen sensor paint =>
  allN (fun i => allN (fun j => implies (ltN i n) (implies (ltN j n)
    (implies (eqN (seen i) (seen j)) (implies (neN (target i) (target j))
      (neN (paint (sensor i)) (paint (sensor j))))))))
.

Definition Budget : nat -> View -> View -> View -> nat -> Prop :=
fun n target seen sensor bits => Encode n target seen sensor (power bits)
.

Definition Sharp : nat -> View -> View -> nat -> Prop :=
fun n target seen b => both (Budget n target seen triv (successor b))
  (deny (Budget n target seen triv b))
.

Definition SixRows : nat -> nat -> nat -> nat -> nat -> nat -> View :=
fun a b c d e f => get (bothList a b (bothList c d (bothList e f emptyList)))
.

Definition Edition : View :=
SixRows zero zero one one two two
.

Definition Profile : View :=
SixRows zero one zero one zero one
.

Definition Image : View :=
SixRows zero one two three two three
.

Definition Warning : View :=
SixRows zero zero one one one one
.

Definition Active : View :=
fun i => choose (before i six) (Image i) four
.

Definition Copied : View :=
fun i => choose (before i six) (Image i) (minus i six)
.

Definition Corner : View :=
SixRows zero one one two two zero
.

Definition Panel : View :=
SixRows zero zero one one two two
.

Definition Launched : View :=
fun i => choose (before i six) one zero
.

Definition MembershipLaw : Prop :=
allN (fun n => allMap (fun target => allMap (fun seen => allN (fun r => allN (fun a => 
  iffP (member (Possible n target seen r) a)
    (someN (fun i => both (ltN i n) (both (eqN (seen i) r) (eqN (target i) a)))))))))
.

Definition VerdictLaw : Prop :=
allN (fun n => allMap (fun target => allMap (fun seen => allN (fun r => allN (fun a => 
  iffP (Justified n target seen r a) (OneAnswer (Possible n target seen r) a))))))
.

Definition EvidenceLaw : Prop :=
allN (fun n => allMap (fun target => allMap (fun seen => allMap (fun sensor => 
  iffP (Solves n target seen sensor) (Refines n target seen sensor)))))
.

Definition ReceiptLaw : Prop :=
allN (fun n => allMap (fun target => allMap (fun seen => 
  iffP (Recover n target seen) (NoMerge n target seen))))
.

Definition ReplayLaw : Prop :=
allN (fun n => allMap (fun target => allMap (fun seen => allMap (fun sensor => allMap (fun post => 
  implies (deny (Refines n target seen sensor))
    (deny (Solves n target seen (fun i => post (sensor i)))))))))
.

Definition WidthLaw : Prop :=
allN (fun n => allMap (fun target => allMap (fun seen => allN (fun slots => 
  iffP (leN (Width n target seen) slots)
    (allN (fun r => leN (num (Possible n target seen r)) slots))))))
.

Definition SlotBudgetLaw : Prop :=
allN (fun n => allMap (fun target => allMap (fun seen => allMap (fun sensor => allN (fun slots => 
  iffP (Encode n target seen sensor slots)
    (both (Refines n target seen sensor) (leN (Width n target seen) slots)))))))
.

Definition PriceLaw : Prop :=
allN (fun n => allMap (fun target => allMap (fun seen => allMap (fun sensor => allN (fun bits => 
  iffP (Budget n target seen sensor bits)
    (both (Refines n target seen sensor) (leN (Width n target seen) (power bits))))))))
.

Definition UnlimitedLaw : Prop :=
allN (fun n => allMap (fun target => allMap (fun seen => allMap (fun sensor => 
  iffP (someN (fun slots => Encode n target seen sensor slots))
    (Refines n target seen sensor)))))
.

Definition UninformedLaw : Prop :=
allN (fun n => allMap (fun target => allMap (fun seen => allMap (fun sensor => allN (fun slots => 
  iffP (Blind n target seen sensor slots)
    (someMap (fun paint => both (Fits n slots (fun i => paint (sensor i)))
      (Color n target seen sensor paint))))))))
.

Definition WitnessLaw : Prop :=
allN (fun n => allMap (fun target => allMap (fun seen => allMap (fun sensor => 
  implies (NoMerge n target sensor) (Solves n target seen sensor)))))
.

Definition PricesLaw : Prop :=
both (eqN (Width six Image anyone) four)
    (both (eqN (Width six Edition anyone) three) (eqN (Width six triv anyone) six))
.

Definition ImagePriceLaw : Prop :=
Sharp six Image anyone one
.

Definition CommitPriceLaw : Prop :=
Sharp six Edition anyone one
.

Definition BuildPriceLaw : Prop :=
Sharp six triv anyone two
.

Definition ControlPriceLaw : Prop :=
Sharp six Image Warning zero
.

Definition OneMoreLaw : Prop :=
both (Sharp six Edition Image zero) (Sharp six triv Image zero)
.

Definition SameReceiptLaw : Prop :=
both (deny (Recover six Image anyone)) (deny (Recover six Edition anyone))
.

Definition SameImageLaw : Prop :=
both (eqN (Image two) (Image four))
  (both (neN (Edition two) (Edition four))
    (deny (someN (fun slots => Encode six Edition anyone Image slots))))
.

Definition TwoLinksLaw : Prop :=
both (Solves six triv Edition Profile)
    (both (deny (Recover six triv Edition)) (deny (Recover six triv Profile)))
.

Definition ControlLaw : Prop :=
both (Solves six Image Warning Profile)
    (both (deny (Recover six Image Warning)) (deny (Recover six Image Profile)))
.

Definition RunOrCopyLaw : Prop :=
both (eqN (Copied zero) (Copied six))
    (both (neN (Active zero) (Active six))
      (deny (someN (fun slots => Encode ten Active anyone Copied slots))))
.

Definition PresenceLaw : Prop :=
both (eqN (Width ten Active anyone) five)
    (both (Sharp ten Active anyone two) (Sharp ten Active Copied zero))
.

Definition TriangleLaw : Prop :=
both (Budget six Corner Panel Corner one)
  (both (deny (Blind six Corner Panel Corner two))
    (Blind six Corner Panel Corner three))
.

Definition LiveLaw : Prop :=
both (Solves ten Active Copied Launched)
  (both (deny (Recover ten Active Copied)) (deny (Recover ten Active Launched)))
.

Definition CertaintyLaw : Prop :=
both (Justified six Edition Image zero zero)
  (both (deny (Justified six Edition Image two one))
        (deny (Justified six Edition Image four zero)))
.

Theorem membership_law : MembershipLaw.
Proof.
  intros n target seen r a. unfold member, Possible, project, keep, entries, distinct.
  rewrite nodup_In, in_map_iff. split.
  - intros [i [ha h]]. apply filter_In in h as [hi hs].
    apply in_seq in hi. apply Nat.eqb_eq in hs.
    exists i. split. exact (proj2 hi). split. exact hs. exact ha.
  - intros [i [hi [hs ha]]]. exists i. split. exact ha.
    apply filter_In. split.
    + apply in_seq. split. exact (Nat.le_0_l _). exact hi.
    + apply Nat.eqb_eq. exact hs.
Qed.

Theorem verdict_law : VerdictLaw.
Proof.
  intros n target seen r a. split.
  - intros [[i [hi hs]] ho]. split.
    + apply (proj2 (membership_law n target seen r a)).
      exists i. exact (conj hi (conj hs (ho i hi hs))).
    + intros v hv. apply (proj1 (membership_law n target seen r v)) in hv.
      destruct hv as [j [hj [hs2 e]]]. unfold eqN in e. subst v. exact (ho j hj hs2).
  - intros [ha ho]. apply (proj1 (membership_law n target seen r a)) in ha.
    destruct ha as [i [hi [hs _]]]. split.
    + exists i. exact (conj hi hs).
    + intros j hj e. apply ho. apply (proj2 (membership_law n target seen r (target j))).
      exists j. exact (conj hj (conj e eq_refl)).
Qed.

Theorem evidence_law : EvidenceLaw.
Proof. exact refinement_law. Qed.

Theorem receipt_law : ReceiptLaw.
Proof. exact recover_law. Qed.

Theorem replay_law : ReplayLaw.
Proof.
  intros n target seen sensor post bad h. apply bad.
  intros i j hi hj s e. apply (proj1 (evidence_law n target seen _) h i j hi hj s).
  exact (f_equal post e).
Qed.

Lemma max_le (l:Shelf) (k:nat) :
  maximum l <= k <-> forall v, In v l -> v <= k.
Proof.
  unfold maximum. induction l as [|x l ih].
  - simpl. split. intros _ v h. contradiction. intros _. exact (Nat.le_0_l k).
  - simpl. rewrite Nat.max_lub_iff, ih. split.
    + intros [hx hl] v [h|h]. now subst v. exact (hl v h).
    + intro h. split. apply h. now left. intros v hv. apply h. now right.
Qed.

Theorem width_law : WidthLaw.
Proof.
  intros n target seen slots. unfold Width, project. split.
  - intros h r. destruct (Possible n target seen r) as [|a tail] eqn:shape.
    + exact (Nat.le_0_l _).
    + assert (hm : member (Possible n target seen r) a) by (rewrite shape; now left).
      apply (proj1 (membership_law n target seen r a)) in hm.
      destruct hm as [i [hi [hs _]]]. unfold eqN in hs. subst r.
      rewrite <- shape. apply (proj1 (max_le _ _) h).
      apply in_map_iff. exists i. split. reflexivity.
      apply in_seq. split. exact (Nat.le_0_l _). exact hi.
  - intro h. apply (proj2 (max_le _ _)). intros v hv.
    apply in_map_iff in hv as [i [hv _]]. subst v. apply h.
Qed.

Lemma fits_width (n slots:nat) (target seen tag:View) :
    Fits n slots tag -> Solves n target seen tag -> Width n target seen <= slots.
Proof.
  intros fit [read h]. apply (proj2 (width_law n target seen slots)). intro r.
  change (length (Possible n target seen r) <= slots).
  assert (sub : incl (Possible n target seen r) (map (read r) (seq 0 slots))).
  { intros a ha. apply (proj1 (membership_law n target seen r a)) in ha.
    destruct ha as [i [hi [hs he]]]. apply in_map_iff. exists (tag i). split.
    - unfold eqN in hs,he. subst r. subst a. exact (h i hi).
    - apply in_seq. split. exact (Nat.le_0_l _). exact (fit i hi). }
  pose proof (NoDup_incl_length (NoDup_nodup Nat.eq_dec _) sub) as v.
  rewrite length_map, length_seq in v. exact v.
Qed.

Lemma at_position (l:Shelf) (v:nat) (h:In v l) :
    position l v < length l /\ get l (position l v) = v.
Proof.
  unfold get. induction l as [|a r ih]. contradiction.
  simpl. destruct (Nat.eqb a v) eqn:same.
  - apply Nat.eqb_eq in same. split. lia. exact same.
  - apply Nat.eqb_neq in same. destruct h as [e|h]. contradiction.
    destruct (ih h) as [h1 h2]. split. lia. exact h2.
Qed.

Theorem slot_budget_law : SlotBudgetLaw.
Proof.
  intros n target seen sensor slots. split.
  - intros [code [fit sol]]. split.
    + intros i j hi hj hs hv.
      apply (proj1 (refinement_law n target seen _) sol i j hi hj hs).
      unfold eqN in *. now rewrite hs,hv.
    + exact (fits_width n slots target seen _ fit sol).
  - intros [adequate bound].
    destruct (proj2 (refinement_law n target seen sensor) adequate) as [read hr].
    assert (listed : forall i, i<n ->
      In (read (seen i) (sensor i)) (Possible n target seen (seen i))).
    { intros i hi. apply (proj2 (membership_law n target seen (seen i) _)).
      exists i. split. exact hi. split. reflexivity. symmetry. exact (hr i hi). }
    exists (fun r w => position (Possible n target seen r) (read r w)). split.
    + intros i hi. exact (Nat.lt_le_trans _ _ _ (proj1 (at_position _ _ (listed i hi)))
        (proj1 (width_law _ _ _ _) bound (seen i))).
    + exists (fun r token => get (Possible n target seen r) token).
      intros i hi. exact (eq_trans (proj2 (at_position _ _ (listed i hi))) (hr i hi)).
Qed.

Theorem price_law : PriceLaw.
Proof. exact (fun n target seen sensor bits => slot_budget_law n target seen sensor (power bits)). Qed.

Theorem unlimited_law : UnlimitedLaw.
Proof.
  intros n target seen sensor. split.
  - intros [slots h]. exact (proj1 (proj1 (slot_budget_law _ _ _ _ _) h)).
  - intro h. exists (Width n target seen).
    apply (proj2 (slot_budget_law _ _ _ _ _)). exact (conj h (Nat.le_refl _)).
Qed.

Theorem uninformed_law : UninformedLaw.
Proof.
  intros n target seen sensor slots. split.
  - intros [paint [hf hd]]. exists paint. split. exact hf.
    intros i j hi hj e d same. exact (d (proj1 (refinement_law _ _ _ _) hd i j hi hj e same)).
  - intros [paint [hf hc]]. exists paint. split. exact hf.
    apply (proj2 (refinement_law _ _ _ _)). intros i j hi hj e h.
    destruct (Nat.eq_dec (target i) (target j)) as [ha|ha].
    + exact ha.
    + exfalso. exact (hc i j hi hj e ha h).
Qed.

Theorem witness_law : WitnessLaw.
Proof.
  intros n t v s h. apply (proj2 (refinement_law n t v s)).
  intros i j hi hj _. exact (h i j hi hj).
Qed.

Theorem prices_law : PricesLaw.
Proof. repeat split. Qed.

Lemma self_refines (n:nat) (t v:View) : Refines n t v triv.
Proof. intros i j _ _ _ same. exact (f_equal t same). Qed.

Lemma sharp_from (n b:nat) (t v:View) :
    power b < Width n t v -> Width n t v <= power (successor b) ->
    Sharp n t v b.
Proof.
  intros lo hi. split.
  - apply (proj2 (price_law _ _ _ _ _)). exact (conj (self_refines _ _ _) hi).
  - intro h. exact (Nat.lt_irrefl _ (Nat.le_lt_trans _ _ _
      (proj2 (proj1 (price_law _ _ _ _ _) h)) lo)).
Qed.

Theorem image_price_law : ImagePriceLaw.
Proof. apply sharp_from; vm_compute; lia. Qed.

Theorem commit_price_law : CommitPriceLaw.
Proof. apply sharp_from; vm_compute; lia. Qed.

Theorem build_price_law : BuildPriceLaw.
Proof. apply sharp_from; vm_compute; lia. Qed.

Theorem control_price_law : ControlPriceLaw.
Proof. apply sharp_from; vm_compute; lia. Qed.

Theorem one_more_law : OneMoreLaw.
Proof. split; apply sharp_from; vm_compute; lia. Qed.

Lemma clash (i j n:nat) (t s:View) :
    i<n -> j<n -> s i=s j -> t i<>t j -> ~ Recover n t s.
Proof. intros hi hj same diff h. exact (diff (proj1 (recover_law _ _ _) h i j hi hj same)). Qed.

Theorem same_receipt_law : SameReceiptLaw.
Proof.
  split.
  - apply (clash 0 1); vm_compute; congruence || lia.
  - apply (clash 0 2); vm_compute; congruence || lia.
Qed.

Theorem same_image_law : SameImageLaw.
Proof.
  split. reflexivity. split. discriminate. intro h.
  assert (wrong : 1=2) by (apply (proj1 (unlimited_law _ _ _ _) h 2 4); vm_compute; congruence || lia).
  discriminate.
Qed.

Theorem two_links_law : TwoLinksLaw.
Proof.
  split.
  - exists (fun rev profile => 2*rev + profile).
    intros [|[|[|[|[|[|i]]]]]] hi; try reflexivity. unfold ltN,six in hi. lia.
  - split.
    + apply (clash 0 1); vm_compute; congruence || lia.
    + apply (clash 0 2); vm_compute; congruence || lia.
Qed.

Theorem control_law : ControlLaw.
Proof.
  split.
  - exists (fun warning profile => 2*warning + profile).
    intros [|[|[|[|[|[|i]]]]]] hi; try reflexivity. unfold ltN,six in hi. lia.
  - split.
    + apply (clash 0 1); vm_compute; congruence || lia.
    + apply (clash 0 2); vm_compute; congruence || lia.
Qed.

Theorem run_or_copy_law : RunOrCopyLaw.
Proof.
  split. reflexivity. split. discriminate. intro h.
  assert (wrong : 0=4) by (apply (proj1 (unlimited_law _ _ _ _) h 0 6); vm_compute; congruence || lia).
  discriminate.
Qed.

Theorem presence_law : PresenceLaw.
Proof. split. reflexivity. split; apply sharp_from; vm_compute; lia. Qed.

Theorem triangle_law : TriangleLaw.
Proof.
  split.
  - apply (proj2 (price_law _ _ _ _ _)). split.
    + intros i j _ _ _ x. exact x.
    + vm_compute. lia.
  - split.
    + intros [code [fit read]].
      pose proof (proj1 (refinement_law _ _ _ _) read) as hc.
      assert (h0 : code 0 < 2) by (apply (fit 0); vm_compute; lia).
      assert (h1 : code 1 < 2) by (apply (fit 1); vm_compute; lia).
      assert (h2 : code 2 < 2) by (apply (fit 3); vm_compute; lia).
      assert (a : code 0 <> code 1).
      { intro e. assert (w : 0=1) by (apply (hc 0 1); try exact e; vm_compute; congruence || lia). discriminate. }
      assert (b : code 1 <> code 2).
      { intro e. assert (w : 1=2) by (apply (hc 2 3); try exact e; vm_compute; congruence || lia). discriminate. }
      assert (c : code 2 <> code 0).
      { intro e. assert (w : 2=0) by (apply (hc 4 5); try exact e; vm_compute; congruence || lia). discriminate. }
      lia.
    + exists triv. split.
      * intros [|[|[|[|[|[|i]]]]]] hi; vm_compute in *; lia.
      * exists (fun _ a => a). intros i _. reflexivity.
Qed.

Theorem live_law : LiveLaw.
Proof.
  split.
  - exists (fun img fresh => if Nat.eqb fresh 0 then 4 else img).
    intros i _. unfold eqN, Launched, Copied, Active, choose. destruct (before i six); reflexivity.
  - split.
    + apply (clash 0 6); vm_compute; congruence || lia.
    + apply (clash 0 1); vm_compute; congruence || lia.
Qed.

Theorem certainty_law : CertaintyLaw.
Proof.
  split.
  - apply (proj2 (verdict_law _ _ _ _ _)). split.
    + now left.
    + intros v [h|h]. exact (eq_sym h). contradiction.
  - split.
    + intros [_ h]. assert (w : 2=1) by (apply (h 4); vm_compute; congruence || lia). discriminate.
    + intro h. pose proof (proj1 (proj1 (verdict_law _ _ _ _ _) h)) as bad. inversion bad.
Qed.
