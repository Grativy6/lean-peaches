From Stdlib Require Import Arith Bool List Lia.
Require Import RunNames Retired CompleteTable Keep Roof Window Faces Radius Count Seven Courier.
Import ListNotations.

Definition joinRows (r t : Frame) := r ++ t.
Definition sameRows (r t : Frame) := r=t.
Definition someDecider (f : (Frame -> Prop) -> Prop) := exists a, f a.
Definition threeOn := bits7 true true true false false false false.
Definition left16 := tray ++ [threeOn].
Definition right14 := tl tray.

Definition BothSafe : Frame -> Frame -> Prop :=
fun r t => both (Works seven r zero zero one) (Works seven t zero zero one)
.

Definition EqualHalves : Frame -> Frame -> Prop :=
fun r t => both (eqN (size r) fifteen) (eqN (size t) fifteen)
.

Definition Thirty : Frame -> Frame -> Prop :=
fun r t => eqN (size (joinRows r t)) (times two fifteen)
.

Definition DividerLaw : Prop :=
allFrame (fun r => allFrame (fun t => implies (Thirty r t)
  (iffP (BothSafe r t)
    (both (EqualHalves r t)
      (allSeen (fun s => both (eqN (load seven r one s) one)
                               (eqN (load seven t one s) one)))))))
.

Definition CutLaw : Prop :=
allFrame (fun r => allFrame (fun t =>
 implies (sameRows (joinRows r t) (joinRows tray tray))
    (iffP (BothSafe r t) (eqN (size r) fifteen))))
.

Definition ShiftLaw : Prop :=
both (sameRows (joinRows tray tray) (joinRows left16 right14))
  (both (BothSafe tray tray)
    (both (deny (BothSafe left16 right14))
      (eqN (Width seven (writeRows right14 (HalfRule seven)) threeOn) three)))
.

Definition AnswerLaw : Prop :=
deny (someDecider (fun answer => allFrame (fun r => allFrame (fun t =>
  implies (Thirty r t) (iffP (answer (joinRows r t)) (BothSafe r t))))))
.

Theorem divider_law : DividerLaw.
Proof.
  intros r t h. change (length (r ++ t)=30) in h. rewrite length_app in h.
  split.
  - intros [u v].
    assert (low : forall z, Works 7 z 0 0 1 -> 15<=length z).
    { intros z ok. apply (proj1 (seven_law (length z))). exists z. split. apply Nat.le_refl. exact ok. }
    pose proof (low r u). pose proof (low t v).
    assert (x : length r=15) by lia. assert (y : length t=15)by lia.
    split. split;assumption. intro s.
    exact (conj (proj1 (partition_law r x) u s) (proj1 (partition_law t y) v s)).
  - intros [[x y] all]. split.
    exact (proj2 (partition_law r x) (fun s => proj1 (all s))).
    exact (proj2 (partition_law t y) (fun s => proj2 (all s))).
Qed.

Lemma two_safe : BothSafe tray tray.
Proof.
  pose proof (proj2 (partition_law tray (proj1 inventory_law)) (proj2 inventory_law))as a.
  exact (conj a a).
Qed.

Theorem cut_law : CutLaw.
Proof.
  intros r t h. change (r++t=tray++tray)in h. split.
  - intro ok. assert (total : Thirty r t).
    { change (length (r++t)=30). rewrite h. reflexivity. }
    exact (proj1 (proj1 (proj1 (divider_law r t total) ok))).
  - intro sizeR.
    assert (unique : forall (a b c d : Frame), a++b=c++d -> length a=length c -> a=c /\ b=d).
    { induction a as [|x a ih];intros b c d u z;destruct c as [|y c];try discriminate.
      split;[reflexivity|exact u]. cbn [app]in u. cbn [length]in z.
      injection u as xy cd. destruct (ih b c d cd ltac:(lia)). subst. auto. }
    destruct (unique r t tray tray h sizeR)as [a b]. rewrite a,b. exact two_safe.
Qed.

Theorem shift_law : ShiftLaw.
Proof.
  assert (same : joinRows tray tray=joinRows left16 right14) by reflexivity.
  split. exact same. split. exact two_safe. split.
  - intro h. pose proof (proj1 (cut_law left16 right14 (eq_sym same)) h)as x.
    change (16=15)in x. discriminate.
  - pose (w := Width 7 (writeRows right14 (HalfRule 7)) threeOn).
    assert (upper : w<=3).
    { apply (proj1 (balanced_law 7 right14 threeOn 3)). exists empty. split.
      unfold center. now left. apply Nat.le_refl. }
    assert (miss : load 7 right14 2 threeOn=0) by (vm_compute;reflexivity).
    change (w=3). destruct (le_dec w 2)as [e|e].
    + pose proof (proj1 (near_iff 7 2 right14 threeOn) (proj2 (balanced_law 7 right14 threeOn 2) e)) as hit.
      lia.
    + lia.
Qed.

Theorem answer_law : AnswerLaw.
Proof.
  intros [answer ok].
  pose proof (proj2 (ok tray tray eq_refl) two_safe)as good.
  apply (proj1 (proj2 (proj2 shift_law))).
  exact (proj1 (ok left16 right14 eq_refl) good).
Qed.
