From Stdlib Require Import Arith PeanoNat ZArith List Lia Bool.
Require Import HeightSteps NarrowSteps StepsAtThree TwoCounters FinalColumn EvenWarning.
Open Scope nat_scope.

Definition eqN (a b : nat) := a = b.
Definition leN (a b : nat) := a <= b.
Definition iffP (a b : Prop) := a <-> b.
Definition implies (a b : Prop) := a -> b.
Definition either (a b : Prop) := a \/ b.
Definition negP (a : Prop) := ~a.
Definition allN (f : nat -> Prop) := forall i, f i.
Definition more := EvenWarning.warning.
Definition hypothesis := EvenWarning.input.
Definition half (k:nat) := RowScale.ways (2*k+1) k=2^(2*k) /\
    EvenWarning.width (2*k+1) k false=2*k /\ EvenWarning.width (2*k+1) k true=2*k+1.
Definition gate := HeightSteps.gate.
Definition crosses (k d:nat) (b:Z) (h:nat) := NarrowSteps.crossing k d b h.
Definition noZeroTen := FinalColumn.sees FinalColumn.rows10.
Definition noZeroTwelve := FinalColumn.sees FinalColumn.rows12.
Definition noZeroFourteen := FinalColumn.sees FinalColumn.rows14.
Definition reads q g p w := TwoCounters.reads q (Z.of_nat g) (Z.of_nat p) (Z.of_nat w).
Definition fits q g p w := TwoCounters.fits q (Z.of_nat g) (Z.of_nat p) (Z.of_nat w).
Definition collision q g := TwoCounters.collision q (Z.of_nat g).
Definition exceptional := EvenWarning.atWorst.
Definition tie := EvenWarning.tie.

Definition HalfwayLaw : Prop :=
allN (fun k => half k)
.

Definition TenLaw : Prop :=
implies (hypothesis 10 96 15 1) (allN (fun n => iffP (more n 10) (eqN n 21)))
.

Definition TwelveLaw : Prop :=
implies (hypothesis 12 415 20 1) (allN (fun n => iffP (more n 12) (eqN n 25)))
.

Definition FourteenLaw : Prop :=
implies (hypothesis 14 4098 23 2) (allN (fun n => iffP (more n 14) (eqN n 29)))
.

Definition StartTenLaw : Prop :=
crosses 10 20 2057 88
.

Definition StartTwelveLaw : Prop :=
crosses 12 24 9743428 249
.

Definition StartFourteenLaw : Prop :=
crosses 14 28 86323213 332
.

Definition EndTenLaw : Prop :=
crosses 10 21 636325 171
.

Definition EndTwelveLaw : Prop :=
crosses 12 40 579326328069 440
.

Definition EndFourteenLaw : Prop :=
crosses 14 300 563520833505906489548708583146209190032046288123721527394948220297938956050571601905713181 4137
.

Definition PriceTenLaw : Prop :=
allN (fun d => iffP (gate 10 96 d) (leN 21 d))
.

Definition PriceTwelveLaw : Prop :=
allN (fun d => iffP (gate 12 415 d) (leN 40 d))
.

Definition PriceFourteenLaw : Prop :=
allN (fun d => iffP (gate 14 4098 d) (leN 300 d))
.

Definition FinalTenLaw : Prop :=
allN (fun q => iffP (noZeroTen q) (leN 15 q))
.

Definition FinalTwelveLaw : Prop :=
allN (fun q => iffP (noZeroTwelve q) (leN 20 q))
.

Definition FinalFourteenLaw : Prop :=
allN (fun q => iffP (noZeroFourteen q) (leN 23 q))
.

Definition ReaderLaw : Prop :=
allN (fun q => allN (fun g => implies (leN 2 q) (implies (either (eqN g 1) (eqN g 2))
  (allN (fun p => allN (fun w => iffP (reads q g p w) (fits q g p w)))))))
.

Definition DescentLaw : Prop :=
allN (fun q => allN (fun g => implies (leN 2 q) (implies (either (eqN g 1) (eqN g 2))
  (negP (collision q g)))))
.

Definition CoupledLaw : Prop :=
allN (fun q => iffP (exceptional q) (leN 23 q))
.

Definition LostLaw : Prop :=
tie 22
.

Theorem halfway_law : HalfwayLaw.
Proof. exact EvenWarning.half. Qed.

Theorem ten_law : TenLaw.
Proof. exact EvenWarning.ten. Qed.

Theorem twelve_law : TwelveLaw.
Proof. exact EvenWarning.twelve. Qed.

Theorem fourteen_law : FourteenLaw.
Proof. exact EvenWarning.fourteen. Qed.

Theorem start_ten_law : StartTenLaw.
Proof.
  (* Transport the row as a number first. On a changed row the
     mismatch is decided before expanding the unary count. *)
  unfold StartTenLaw,crosses.
  refine (eq_rect 2057%Z (fun b=>NarrowSteps.crossing 10 20 b 88) StepsAtThree.first10 _ _).
  reflexivity.
Qed.

Theorem start_twelve_law : StartTwelveLaw.
Proof. exact StepsAtThree.first12. Qed.

Theorem start_fourteen_law : StartFourteenLaw.
Proof. exact StepsAtThree.first14. Qed.

Theorem end_ten_law : EndTenLaw.
Proof. exact StepsAtThree.end10. Qed.

Theorem end_twelve_law : EndTwelveLaw.
Proof. exact StepsAtThree.end12. Qed.

Theorem end_fourteen_law : EndFourteenLaw.
Proof. exact StepsAtThree.end14. Qed.

Theorem price_ten_law : PriceTenLaw.
Proof. exact StepsAtThree.price10. Qed.

Theorem price_twelve_law : PriceTwelveLaw.
Proof. exact StepsAtThree.price12. Qed.

Theorem price_fourteen_law : PriceFourteenLaw.
Proof. exact StepsAtThree.price14. Qed.

Theorem final_ten_law : FinalTenLaw.
Proof. exact FinalColumn.digits10. Qed.

Theorem final_twelve_law : FinalTwelveLaw.
Proof. exact FinalColumn.digits12. Qed.

Theorem final_fourteen_law : FinalFourteenLaw.
Proof. exact FinalColumn.digits14. Qed.

Theorem reader_law : ReaderLaw.
Proof. intros q g h ok p w. unfold leN in h. unfold either,eqN in ok. apply TwoCounters.criterion;lia. Qed.

Theorem descent_law : DescentLaw.
Proof. intros q g h ok. unfold leN in h. unfold either,eqN in ok. apply TwoCounters.impossible;lia. Qed.

Theorem coupled_law : CoupledLaw.
Proof. exact EvenWarning.price. Qed.

Theorem lost_law : LostLaw.
Proof. exact (EvenWarning.pair 22 ltac:(lia)). Qed.
