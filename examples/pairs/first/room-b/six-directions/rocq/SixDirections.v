From Stdlib Require Import Arith Arith.Factorial List PeanoNat ZArith Reals.
Require SixBinary SixSimple SixPrices Turns PositiveSix FourSwitches.
Open Scope nat_scope.

Definition negP (a : Prop) := ~a.
Definition allN (f : nat -> Prop) := forall i, f i.
Definition nextN (a : nat) := S a.
Definition tally k n :=
  forall (A:Type) (s:Turns.data k A),exists xs,NoDup xs /\ length xs=n /\
    forall x,In x xs <-> Turns.test s x.
Definition axis := Turns.real_count.
Definition alternating k := SixSimple.family k (-1)%Z =
  (if Nat.even k then Z.of_nat (fact k) else 0%Z).
Definition above := forall x:R,(0<PositiveSix.g x)%R.
Definition certificate :=
  SixSimple.eqCert SixSimple.poly (SixSimple.deriv 1 (tl SixSimple.poly))=
  cons 8331256%Z (repeat 0%Z 10).
Definition firstDigit :=
   forall x:Z,SixSimple.family 6 x=(SixBinary.g x+2*SixSimple.tweak x)%Z.
Definition onePath := SixBinary.unique_path.
Definition price n := forall x y:Z,
   (SixBinary.price n | SixPrices.half x-SixPrices.half y)%Z <-> (SixBinary.price n | x-y)%Z.
Definition oneEnding n m := exists u:Z,(0<=u<SixBinary.price n)%Z /\ forall x:Z,
   (SixBinary.price m | SixBinary.g x)%Z <-> (SixBinary.price n | x-u)%Z.
Definition actual d := FourSwitches.estimate 6=Some d.
Definition separation (n m:nat) := (onePath /\ n=1) /\ n+m=6.

Definition OriginalLaw : Prop :=
allN (fun k => tally k k)
.

Definition AxisLaw : Prop :=
allN (fun k => axis k)
.

Definition CenterLaw : Prop :=
allN (fun k => alternating k)
.

Definition PositiveLaw : Prop :=
above
.

Definition BezoutLaw : Prop :=
certificate
.

Definition ReductionLaw : Prop :=
firstDigit
.

Definition UniqueLaw : Prop :=
onePath
.

Definition PrecisionLaw : Prop :=
allN (fun n => price n)
.

Definition WidthLaw : Prop :=
allN (fun n => oneEnding n (nextN n))
.

Definition CensusLaw : Prop :=
actual 0
.

Definition MissingLaw : Prop :=
separation 1 5
.

Theorem original_law : OriginalLaw.
Proof. exact Turns.all. Qed.

Theorem axis_law : AxisLaw.
Proof. exact Turns.axis. Qed.

Theorem center_law : CenterLaw.
Proof. intro k. exact (proj1 (SixSimple.signs k)). Qed.

Theorem positive_law : PositiveLaw.
Proof. exact PositiveSix.no_real. Qed.

Theorem bezout_law : BezoutLaw.
Proof. exact SixSimple.coefficients. Qed.

Theorem reduction_law : ReductionLaw.
Proof. exact SixSimple.reduction. Qed.

Theorem unique_law : UniqueLaw.
Proof. exact SixBinary.unique. Qed.

Theorem precision_law : PrecisionLaw.
Proof. intros n x y. exact (SixPrices.isometry x y n). Qed.

Theorem width_law : WidthLaw.
Proof. exact SixPrices.two_at_a_time. Qed.

Theorem census_law : CensusLaw.
Proof. vm_compute. reflexivity. Qed.

Theorem missing_law : MissingLaw.
Proof. exact (conj (conj SixBinary.unique eq_refl) eq_refl). Qed.
