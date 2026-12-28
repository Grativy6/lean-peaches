From Stdlib Require Import Arith PeanoNat Lia List.
Require BandCount ScreenDigits TwoExamples.

Definition eqN (a b : nat) := a = b.
Definition ltN (a b : nat) := a < b.
Definition leN (a b : nat) := a <= b.
Definition eqB (a b : bool) := a = b.
Definition iffP (a b : Prop) := a <-> b.
Definition implies (a b : Prop) := a -> b.
Definition both (a b : Prop) := a /\ b.
Definition negP (a : Prop) := ~a.
Definition allN (f : nat -> Prop) := forall i, f i.
Definition allMask (f : (nat -> bool) -> Prop) := forall s, f s.
Definition someN (f : nat -> Prop) := exists i, f i.
Definition timesN (a b : nat) := a*b.
Definition yesB := true.
Definition price := ScreenDigits.price.
Definition reads := ScreenDigits.decides.
Definition ask := ScreenDigits.pick.
Definition width := ScreenDigits.width.
Definition steps := BandCount.levels.
Definition population m := 2^(m-1).
Definition accepted := BandCount.answered.
Definition pending m t := ScreenDigits.gate m (ScreenDigits.digits m t).
Definition litAll := TwoExamples.bright.
Definition legal := TwoExamples.allowed.
Definition slots := BandCount.slots.
Definition bright := BandCount.bright.

Definition Contains : nat -> (nat -> bool) -> Prop :=
fun m D => allN (fun i => implies (eqB (ask m i) yesB) (eqB (D i) yesB))
.

Definition EveryLaw : Prop :=
allN (fun m => allMask (fun D => implies (leN 28 m)
  (iffP (reads m D) (Contains m D))))
.

Definition PriceLaw : Prop :=
allN (fun m => allMask (fun D => implies (leN 28 m) (implies (reads m D)
  (leN (width m) (price m D)))))
.

Definition ExactLaw : Prop :=
allN (fun m => implies (leN 28 m)
  (both (reads m (ask m)) (eqN (price m (ask m)) (width m))))
.

Definition ShareLaw : Prop :=
allN (fun m => implies (leN 28 m)
  (ltN (timesN 507 (population m)) (timesN 512 (accepted m))))
.

Definition ProductLaw : Prop :=
allN (fun m => implies (leN 28 m)
  (eqN (timesN (accepted m) (slots (steps m))) (timesN (population m) (bright (steps m)))))
.

Definition MarginLaw : Prop :=
allN (fun m => implies (leN 28 m)
  (ltN (timesN (timesN 127 511) (population m)) (timesN (timesN 128 512) (accepted m))))
.

Definition CrossLaw : Prop :=
allN (fun m => implies (leN 28 m)
  (both (someN (fun t => both (legal m t) (both (pending m t) (litAll m t))))
    (someN (fun t => both (legal m t) (both (negP (pending m t)) (negP (litAll m t)))))))
.

Theorem every_law : EveryLaw.
Proof.
  intros m D H. unfold iffP,reads. rewrite (ScreenDigits.description m D H).
  unfold Contains,allN,implies,eqB,ask,yesB. split;intros F i E;apply F;now apply ScreenDigits.pick_ok.
Qed.

Theorem price_law : PriceLaw.
Proof. intros m D H E. exact (ScreenDigits.minimal m D H E). Qed.
Theorem exact_law : ExactLaw.
Proof.
  intros m H. split.
  - apply (proj2 (every_law m (ask m) H)). intros i E. exact E.
  - exact (ScreenDigits.exact_price _ H).
Qed.

Theorem share_law : ShareLaw.
Proof. exact BandCount.share. Qed.
Theorem product_law : ProductLaw.
Proof. intros m H. exact (BandCount.product m (steps m) H (Nat.le_refl _)). Qed.
Theorem margin_law : MarginLaw.
Proof. exact BandCount.better. Qed.
Theorem cross_law : CrossLaw.
Proof. exact TwoExamples.both. Qed.
