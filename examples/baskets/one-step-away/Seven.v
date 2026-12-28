From Stdlib Require Import Arith Bool List Lia.
Require Import RunNames Retired CompleteTable Keep Roof Window Faces Radius Count.
Import ListNotations.

Definition seven := 7.
Definition fifteen := 15.
Definition bits7 (a b c d e f g : bool) : Seen :=
  lead a (lead b (lead c (lead d (lead e (lead f (lead g empty)))))).
(* R1 through R7 in argument order. The empty view is supplied separately. *)
Definition tray : Frame := [
  (bits7 true true true false false false false);
  (bits7 true false false true true false false);
  (bits7 true false false false false true true);
  (bits7 false true false true false true false);
  (bits7 false true false false true false true);
  (bits7 false false true true false false true);
  (bits7 false false true false true true false);
  (bits7 false false false true true true true);
  (bits7 false true true false false true true);
  (bits7 false true true true true false false);
  (bits7 true false true false true false true);
  (bits7 true false true true false true false);
  (bits7 true true false false true true false);
  (bits7 true true false true false false true);
  (bits7 true true true true true true true)].

Definition InventoryLaw : Prop :=
both (eqN (size tray) fifteen)
     (allSeen (fun s => eqN (load seven tray one s) one))
.

Definition SevenLaw : Prop :=
allN (fun m => iffP (FixedSize seven m zero zero one) (leN fifteen m))
.

Definition TailoredLaw : Prop :=
allN (fun m => iffP (Tailored seven m zero zero one) (leN fifteen m))
.

Definition PartitionLaw : Prop :=
allFrame (fun r => implies (eqN (size r) fifteen)
  (iffP (Works seven r zero zero one) (allSeen (fun s => eqN (load seven r one s) one))))
.

Definition SamePriceLaw : Prop :=
allFrame (fun r => iffP (Works seven r zero zero one)
  (CanPause seven (writeRows r (HalfRule seven)) zero zero one))
.

Definition penalty (r : Frame) s := if load 7 r 1 s =? 1 then 1 else 2.

Lemma check_exact r (h : mass 7 (penalty r) = power 7) s : load 7 r 1 s = 1.
Proof.
  assert (stable : stableOn 7 (penalty r)).
  { intros x y eq. pose proof (stable_score 7 1 (empty::r) x y eq) as e.
    change (load 7 r 1 x=load 7 r 1 y) in e. unfold penalty. now rewrite e. }
  assert (each : forall z, 1<=penalty r z).
  { intro z. unfold penalty. destruct (load 7 r 1 z =? 1);lia. }
  pose proof (every_one _ _ stable each h s) as done.
  unfold penalty in done. destruct (load 7 r 1 s =? 1)eqn:e.
  - now apply Nat.eqb_eq.
  - discriminate.
Qed.

Theorem inventory_law : InventoryLaw.
Proof.
  split. reflexivity. intro s. apply check_exact. vm_compute. reflexivity.
Qed.
Theorem partition_law : PartitionLaw.
Proof.
  intros r h. unfold iffP. rewrite (uniform_law _ _ _ _ _).
  apply (tight_law 7 r 1). change (size r=15)in h. change (128 = S (size r)*8). now rewrite h.
Qed.
Theorem seven_law : SevenLaw.
Proof.
  intro m. split.
  - intro fixed. pose proof (floor_law 7 m (proj2 (order_law _ _ _ _ _) fixed)) as bound.
    change (128 <= S m*8)in bound. change (15<=m). lia.
  - intro bound. exists tray. split. exact bound.
    exact (proj2 (partition_law _ (proj1 inventory_law)) (proj2 inventory_law)).
Qed.
Theorem tailored_law : TailoredLaw.
Proof. intro m. exact (iff_trans (order_law _ _ _ _ _) (seven_law m)). Qed.
Theorem same_price_law : SamePriceLaw.
Proof.
  intro r. pose proof (proj1 (ceiling_law seven)) as ok. split.
  - intro h. exact (h _ ok).
  - intro h. apply (proj2 (uniform_law _ _ _ _ _)). intro s.
    assert (e : Extends seven (writeRows r (HalfRule seven))) by
      (exists (HalfRule seven);exact (wrote _ _ ok r)).
    exact (proj2 (balanced_law seven r s _) (proj1 (trade_law seven _ e 0 0 1) h s)).
Qed.
