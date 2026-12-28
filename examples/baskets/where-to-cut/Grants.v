From Stdlib Require Import Arith Bool List Lia.
Require Import RunNames Retired CompleteTable Keep Roof Window Faces Radius Count Seven Courier Divider Seal.
Require Import LineItems Shortest Interval Position Quotes.
Import ListNotations.

Definition reserve (r : Frame) := Works 7 r 0 0 1.
Definition thirty := 30.
Definition fifteenQuotes := conflict 15 15 (LineItems.Demo 14).

Definition FixedLaw : Prop :=
Price reserve fifteen
.

Definition RecoverLaw : Prop :=
allMap (fun tag => iffP (knows reserve reserve thirty tag) (Reads tag))
.

Definition RecordLaw : Prop :=
allN (fun m => allN (fun b => iffP (possible reserve reserve m (power b))
  (leN (Spaces m fifteen fifteen) (power b))))
.

Definition TransferLaw : Prop :=
allN (fun m => allMap (fun tag =>
  iffP (knows reserve reserve m tag) (knows fifteenQuotes fifteenQuotes m tag)))
.

Definition BreakLaw : Prop :=
both (possible reserve reserve thirty two)
   (both (deny (possible reserve reserve (successor thirty) two))
     (possible reserve reserve (successor thirty) three))
.

Theorem fixed_law : FixedLaw.
Proof.
  split. change (1<=15). lia. split.
  - intros r h. apply (proj1 (seven_law (length r))). exists r. split.
    apply Nat.le_refl. exact h.
  - split.
    + exists empty. intros xs ys stays ok.
      apply (proj2 (uniform_law 7 ys 0 0 1)). intro s.
      destruct ((proj1 (uniform_law 7 xs 0 0 1) ok) s)as [x [mem d]].
      exists x. split. 2:exact d. unfold center in *. destruct mem as [e|t].
      * now left.
      * destruct (stays x t). left. congruence. now right.
    + exists tray. split. reflexivity. exact (proj1 two_safe).
Qed.
Theorem recover_law : RecoverLaw.
Proof.
  intro tag. split.
  - intro knowsTag. apply (proj2 (seal_law tag)).
    pose proof (proj1 (tag_law _ _ _ _ _ fixed_law fixed_law 30 tag) knowsTag)as apart.
    intros i range same. exact (eq_sym (apart 15 i (conj (Nat.le_refl 15) (Nat.le_refl 30)) range (eq_sym same))).
  - intro reads. pose proof (proj1 (seal_law tag) reads)as h.
    apply (proj2 (tag_law _ _ _ _ _ fixed_law fixed_law 30 tag)).
    intros i j [lo hi] cap same.
    change (15<=i)in lo. change (i+15<=30)in hi.
    assert (i=15)by lia. subst i. exact (eq_sym (h j cap (eq_sym same))).
Qed.
Theorem record_law : RecordLaw.
Proof. intros m bits. exact (Position.width_law _ _ _ _ _ fixed_law fixed_law m bits). Qed.
Theorem transfer_law : TransferLaw.
Proof.
  intros m tag. assert (p : Price fifteenQuotes 15) by
    exact (minimum_law 15 15 14 _ _ (dedicated_law 14 15 (Nat.lt_succ_diag_r 14))).
  exact (iff_trans (tag_law _ _ _ _ _ fixed_law fixed_law m tag)
     (iff_sym (tag_law _ _ _ _ _ p p m tag))).
Qed.
Theorem break_law : BreakLaw.
Proof.
  pose proof (stamp_law _ _ _ _ _ fixed_law fixed_law)as h.
  split. exact (proj2 (h 30 2) (Nat.le_refl 2)).
  split. intro bad. pose proof (proj1 (h 31 2) bad)as e. change (3<=2)in e. lia.
  exact (proj2 (h 31 3) (Nat.le_refl 3)).
Qed.
