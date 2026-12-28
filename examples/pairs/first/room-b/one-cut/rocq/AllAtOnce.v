From Stdlib Require Import Arith Lia.
Require Import IntegerForms CommonCut OneCurve LastSample.

Definition neN (a b : nat) := a <> b.
Definition ltN (a b : nat) := a < b.
Definition leN (a b : nat) := a <= b.
Definition eqB (a b : bool) := a = b.
Definition iffP (a b : Prop) := a <-> b.
Definition implies (a b : Prop) := a -> b.
Definition both (a b : Prop) := a /\ b.
Definition negP (a : Prop) := ~a.
Definition allN (f : nat -> Prop) := forall i, f i.
Definition allSet (f : (nat -> Prop) -> Prop) := forall s, f s.
Definition allMap (f : (nat -> nat) -> Prop) := forall p, f p.
Definition someN (f : nat -> Prop) := exists i, f i.
Definition yesB := true.
Definition upwards := rising.
Definition allTable (P:Table->Prop) := forall a, P a.
Definition onSamples (P:(nat->nat->nat->Prop)->Prop) :=
  forall sample, Sources sample -> P sample.

Definition Together : nat -> (nat -> nat -> bool) -> Prop :=
fun n a => someN (fun k => allN (fun i => implies (leN i n) (eqB (a k i) yesB)))
.

Definition Keeps : nat -> (nat -> nat -> bool) -> Prop :=
fun n a => allN (fun i => implies (leN i n)
  (someN (fun base => allN (fun k => implies (leN base k) (eqB (a k i) yesB)))))
.

Definition SharedLaw : Prop :=
allN (fun n => allMap (fun h => allTable (fun a => implies (upwards h)
  (iffP (Forces n h a) (Together n a)))))
.

Definition LaterLaw : Prop :=
allN (fun n => allTable (fun a => implies (Keeps n a)
  (someN (fun base => allN (fun k => implies (leN base k)
    (allN (fun i => implies (leN i n) (eqB (a k i) yesB))))))))
.

Definition RotationLaw : Prop :=
allN (fun n => allN (fun j => implies (leN j n) (allN (fun start =>
  someN (fun k => both (leN start k) (allN (fun i => implies (leN i n)
    (implies (neN i j) (eqB (omitOne n k i) yesB)))))))))
.

Definition FailureLaw : Prop :=
allN (fun n => allMap (fun h => negP (Forces n h (omitOne n))))
.

Definition SpacingLaw : Prop :=
allN (fun n => allN (fun s => allSet (fun E => allMap (fun w =>
  implies (onCurve n s E) (implies (spaced n s w)
    (negP (allN (fun i => implies (leN i n) (E (w i))))))))))
.

Definition OriginalLaw : Prop :=
onSamples (fun sample => allN (fun b => allN (fun i =>
  implies (leN b 1) (implies (leN 4 i) (someN (fun base => allN (fun m =>
    implies (leN base m) (negP (sample b i m)))))))))
.

Definition EscapeLaw : Prop :=
onSamples (fun sample => allN (fun bound => someN (fun base =>
  allN (fun m => implies (leN base m) (allN (fun b => implies (leN b 1)
    (allN (fun i => implies (leN 4 i)
      (implies (sample b i m) (ltN bound i))))))))))
.

Theorem shared_law : SharedLaw.
Proof.
  intros n h a inc.
  exact (conj (necessary n h a) (common n h a inc)).
Qed.

Theorem later_law : LaterLaw.
Proof.
  intros n a tail.
  exact (one_limit (fun i k=>a k i=true) n tail).
Qed.

Theorem rotation_law : RotationLaw.
Proof. exact repeated. Qed.

Theorem failure_law : FailureLaw.
Proof.
  intros n h forced.
  exact (quorum n (necessary n h _ forced)).
Qed.

Theorem spacing_law : SpacingLaw.
Proof. exact spaced_out. Qed.

Theorem original_law : OriginalLaw.
Proof. exact LastSample.fixed. Qed.

Theorem escape_law : EscapeLaw.
Proof. exact LastSample.escapes. Qed.
