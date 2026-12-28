From Stdlib Require Import List ZArith Arith Lia Bool.
Require FourSites EarlyWatch WhyTwo AllDigits Answers FourScreens Ninety.
Import ListNotations.
Open Scope nat_scope.

Definition eqN (a b : nat) := a = b.
Definition neN (a b : nat) := a <> b.
Definition ltN (a b : nat) := a < b.
Definition leN (a b : nat) := a <= b.
Definition eqB (a b : bool) := a = b.
Definition iffP (a b : Prop) := a <-> b.
Definition implies (a b : Prop) := a -> b.
Definition both (a b : Prop) := a /\ b.
Definition either (a b : Prop) := a \/ b.
Definition negP (a : Prop) := ~a.
Definition allN (f : nat -> Prop) := forall i, f i.
Definition allMask (f : (nat -> bool) -> Prop) := forall s, f s.
Definition someN (f : nat -> Prop) := exists i, f i.
Definition plusN (a b : nat) := a+b.
Definition yesB := true.
Definition asN := Z.to_nat.
Definition powTwo (k:nat) := 2^k.
Definition low k d := k mod 2^d.
Definition someList (P:list nat->Prop) := exists xs,P xs.
Definition inList := @In nat.
Definition uniqueRows := @NoDup nat.
Definition lengthN := @length nat.
Definition reaches := FourSites.reaches.
Definition passes := EarlyWatch.paths.
Definition push := @cons nat.
Definition emptyL : list nat := [].
Definition digit := WhyTwo.observes.
Definition below (q i:nat) := (i<?q).

Definition Reference : nat :=
asN 862346668373792835760175
.

Definition Base : nat :=
asN 9985152333594297462852007050927693361199
.

Definition One : nat :=
asN 97097438265354544109475906553460355493935
.

Definition Five : nat :=
asN 445546581992395530695971504563591004024879
.

Definition Accurate : nat -> nat -> Prop :=
fun k d => someN (fun b => allN (fun q => implies (leN b q)
  (someList (fun xs => both (uniqueRows xs) (both
    (allN (fun r => iffP (reaches k q r) (inList r xs)))
    (eqN (plusN (lengthN xs) d) k))))))
.

Definition Full : nat -> Prop :=
fun s => allN (fun j => implies (ltN j 44) (Accurate (plusN s j) 0))
.

Definition Screened : nat -> Prop :=
fun s => both (passes s) (negP (both
  (eqN (low s 74) (asN 7699581298329487665199))
  (neN (low s 77) (asN 7699581298329487665199))))
.

Definition Trial : nat -> Prop :=
fun s => either (eqN s Reference) (either (eqN s Base)
  (either (eqN s One) (eqN s Five)))
.

Definition Taps : list nat :=
push 85 (push 86 (push 87 (push 88 (push 93 (push 94 (push 97 (push 99 (push 102 (push 104 (push 105 (push 109 (push 110 (push 113 (push 114 (push 115 (push 116 (push 117 (push 118 (push 119 (push 120 (push 121 (push 122 (push 124 (push 126 (push 128 (push 130 (push 131 (push 132 (emptyL)))))))))))))))))))))))))))))
.

Definition Agree : (nat -> bool) -> nat -> nat -> Prop :=
fun take x y => allN (fun i => implies (eqB (take i) yesB) (eqB (digit x i) (digit y i)))
.

Definition Reads : (nat -> bool) -> Prop :=
fun take => allN (fun x => allN (fun y => implies (Trial x) (implies (Trial y)
  (implies (Agree take x y) (iffP (Full x) (Full y))))))
.

Definition Needs : (nat -> bool) -> Prop :=
fun take => both (eqB (take 138) yesB) (someN (fun j => both (inList j Taps) (eqB (take j) yesB)))
.

Definition OriginalLaw : Prop :=
both (Full Reference) (both (negP (Full Base))
  (both (eqN (low Base 83) (low Reference 83)) (both (Screened Base)
   (both (Accurate (plusN Reference 17) 0) (Accurate (plusN Base 17) 2)))))
.

Definition SwitchLaw : Prop :=
both (eqN Five (plusN One (powTwo 138))) (both (eqN (low One 138) (low Five 138))
  (both (Accurate (plusN One 17) 2) (Accurate (plusN Five 17) 0)))
.

Definition EarlierLaw : Prop :=
allN (fun s => implies (Trial s) (both (Screened s) (eqN (low s 83) Reference)))
.

Definition WholeLaw : Prop :=
Full Five
.

Definition SelectionLaw : Prop :=
allMask (fun take => iffP (Reads take) (Needs take))
.

Definition SizeLaw : Prop :=
both (eqN (lengthN Taps) 29) (uniqueRows Taps)
.

Definition WidthLaw : Prop :=
allN (fun q => iffP (Reads (below q)) (leN 139 q))
.

Lemma ref_value : Z.of_nat Reference=WhyTwo.ref.
Proof. unfold Reference,asN;apply Z2Nat.id;discriminate. Qed.
Lemma base_value : Z.of_nat Base=WhyTwo.zero.
Proof. unfold Base,asN;apply Z2Nat.id;discriminate. Qed.
Lemma one_value : Z.of_nat One=WhyTwo.first.
Proof. unfold One,asN;apply Z2Nat.id;discriminate. Qed.
Lemma five_value : Z.of_nat Five=WhyTwo.fifth.
Proof. unfold Five,asN;apply Z2Nat.id;discriminate. Qed.

Theorem earlier_law : EarlierLaw.
Proof.
  intro s;exact (FourScreens.stays _ _ _ _ s ref_value base_value one_value five_value).
Qed.
Theorem whole_law : WholeLaw.
Proof. exact (Answers.scan _ _ five_value Ninety.last_block). Qed.

Theorem original_law : OriginalLaw.
Proof.
  pose proof (Answers.scan _ _ ref_value Ninety.prior_block) as F.
  pose proof (Answers.enter _ _ base_value Ninety.stopped) as U.
  destruct (earlier_law Base (or_intror (or_introl eq_refl))) as [P B].
  destruct (earlier_law Reference (or_introl eq_refl)) as [_ D].
  refine (conj F (conj (Answers.incompatible _ U) (conj _ (conj P (conj _ U))))).
  - exact (eq_trans B (eq_sym D)).
  - exact (F 17 ltac:(lia)).
Qed.

Theorem switch_law : SwitchLaw.
Proof.
  destruct (FourScreens.gap _ _ one_value five_value) as [A B].
  refine (conj A (conj B (conj (Answers.enter _ _ one_value Ninety.lost_one) _))).
  exact (whole_law 17 ltac:(unfold ltN;lia)).
Qed.

Theorem selection_law : SelectionLaw.
Proof.
  exact (Answers.select Reference Base One Five ref_value base_value one_value five_value
    (Answers.scan _ _ ref_value Ninety.prior_block)
    (Answers.enter _ _ base_value Ninety.stopped)
    (Answers.enter _ _ one_value Ninety.lost_one) (Answers.scan _ _ five_value Ninety.last_block)).
Qed.
Theorem size_law : SizeLaw.
Proof. exact (conj eq_refl FourScreens.distinct). Qed.
Theorem width_law : WidthLaw.
Proof.
  intro q. exact (iff_trans (selection_law (below q)) (Answers.width_iff q)).
Qed.
