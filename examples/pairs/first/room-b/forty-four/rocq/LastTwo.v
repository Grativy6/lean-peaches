From Stdlib Require Import ZArith Lia Arith.
Require FortyFour DepthWords.
Open Scope nat_scope.

Definition ltN (a b : nat) := a < b.
Definition leN (a b : nat) := a <= b.
Definition iffP (a b : Prop) := a <-> b.
Definition implies (a b : Prop) := a -> b.
Definition both (a b : Prop) := a /\ b.
Definition negP (a : Prop) := ~a.
Definition allN (f : nat -> Prop) := forall i, f i.
Definition someN (f : nat -> Prop) := exists i, f i.
Definition plusN (a b : nat) := a+b.
Definition direct k := FortyFour.red (Z.of_nat k).
Definition fires k q := FortyFour.fire (Z.of_nat k) q.
Definition missing k := FortyFour.gap (Z.of_nat k).
Definition eligible s := FortyFour.entry (Z.of_nat s).
Definition sameLow p k l := (Z.of_nat k mod DepthWords.size p = Z.of_nat l mod DepthWords.size p)%Z.

Definition First : nat -> Prop :=
fun s => allN (fun i => implies (ltN i 44) (negP (direct (plusN s i))))
.

Definition Survives : nat -> Prop :=
fun s => allN (fun i => implies (ltN i 44)
  (both (negP (direct (plusN s i)))
    (allN (fun q => implies (leN 8 q) (negP (fires (plusN s i) q))))))
.

Definition Shortcut : nat -> Prop :=
fun s => both (eligible s) (both (negP (fires (plusN s 12) 9))
  (allN (fun q => implies (both (leN 8 q) (leN q 70))
    (negP (fires (plusN s 31) q)))))
.

Definition Reads : nat -> Prop :=
fun p => allN (fun s => allN (fun t => implies (sameLow p s t) (iffP (Survives s) (Survives t))))
.

Definition CoverageLaw : Prop :=
allN (fun s => someN (fun k => both (both (leN s k) (ltN k (plusN s 45))) (missing k)))
.

Definition DirectLaw : Prop :=
allN (fun s => someN (fun k => both (both (leN s k) (ltN k (plusN s 45))) (direct k)))
.

Definition StartLaw : Prop :=
allN (fun s => iffP (First s) (eligible s))
.

Definition ShortcutLaw : Prop :=
allN (fun s => iffP (Survives s) (Shortcut s))
.

Definition PriceLaw : Prop :=
allN (fun p => iffP (Reads p) (leN 76 p))
.

Definition ExampleLaw : Prop :=
both (Survives (plusN 3000 3063)) (both (negP (Survives 47)) (negP (Survives 559)))
.

Theorem coverage_law : CoverageLaw.
Proof.
  intro s. destruct (FortyFour.walk s) as [k [K G]]. exists k. split;[exact K|now left].
Qed.
Theorem direct_law : DirectLaw.
Proof. exact FortyFour.walk. Qed.

Lemma on_first s : First s <-> FortyFour.first (Z.of_nat s).
Proof.
  unfold First,direct,FortyFour.first,allN,implies,ltN,plusN,negP.
  split;intros T i I;specialize (T i I);[now rewrite Nat2Z.inj_add in T|now rewrite Nat2Z.inj_add].
Qed.
Lemma on_both s : Survives s <-> FortyFour.clear (Z.of_nat s).
Proof.
  unfold Survives,direct,fires,FortyFour.clear,allN,implies,ltN,leN,plusN,negP,both.
  split;intros T i I;specialize (T i I);[now rewrite Nat2Z.inj_add in T|now rewrite Nat2Z.inj_add].
Qed.
Theorem start_law : StartLaw.
Proof. intro s. unfold iffP. rewrite on_first. apply FortyFour.initial. Qed.
Theorem shortcut_law : ShortcutLaw.
Proof.
  intro s. unfold iffP. rewrite on_both,FortyFour.reduce.
  unfold Shortcut,plusN,fires. rewrite !Nat2Z.inj_add. reflexivity.
Qed.
Theorem price_law : PriceLaw.
Proof.
  intro p. unfold iffP,leN. rewrite <- (FortyFour.price p).
  unfold Reads,implies,allN,iffP,FortyFour.enough.
  split;intros H s t E;specialize (H s t E);
    [now rewrite !on_both in H|now rewrite !on_both].
Qed.

Theorem example_law : ExampleLaw.
Proof.
  unfold ExampleLaw,both,negP. rewrite !on_both.
  split.
  - apply FortyFour.clear_test;vm_compute;reflexivity||discriminate.
  - split;intro T;apply FortyFour.reduce in T.
    + apply (proj2 (proj2 T) 10 ltac:(lia)). vm_compute;reflexivity.
    + apply (proj1 (proj2 T)). vm_compute;reflexivity.
Qed.
