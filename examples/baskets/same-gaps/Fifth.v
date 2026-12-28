From Stdlib Require Import Arith Bool List ZArith Lia.
Import ListNotations.
Require Import SunflowerGaps OneBend Frames Shelter ThreeOnOne Threshold TwoEdges BoxTurn FlatFour DecideFour Receipts.
Local Open Scope Z_scope.


Definition first (a:Spot) (l:Field) := a::l.
Definition Five : Field :=
first (pt 660 (-118)) (four (pt (-74) 850) (pt (-468) 598) (pt (-546) (-437)) (pt (-71) (-887)))
.

Definition Kiss : Field :=
four (pt (-236) (-150)) (pt (-336) (-208)) (pt (-145) (-160)) (pt 132 (-186))
.

Definition Square : Field :=
four (pt 0 0) (pt 5 0) (pt 5 5) (pt 0 5)
.

Definition FiveLaw : Prop :=
both (yes (Pass yesN Five)) (yes (Scan yesN noneN Five))
.

Definition LimitLaw : Prop :=
both (AllOf yesN Five) (deny (FitsAll yesN Five))
.

Definition CornerLaw : Prop :=
both (deny (FitsAll noneN Kiss)) (FitsAll yesN Kiss)
.

Definition SquareLaw : Prop :=
both (deny (FitsAll noneN Square)) (allN (fun w => imp (positive w) (FitsAll w Square)))
.

Definition SmallGapLaw : Prop :=
allN (fun k => iffP (Miss yesN k) (below (plus (plus two two) yesN) k))
.

Theorem five_law : FiveLaw.
Proof. split;vm_compute;reflexivity. Qed.

Theorem limit_law : LimitLaw.
Proof.
 split;[exact (proj1 (each_law _ _) (proj1 five_law))|].
 intro f. pose proof (two_arms_law _ _ (proj2 five_law) f)as h. change (5<=4)%nat in h. lia.
Qed.

Theorem small_gap_law : SmallGapLaw.
Proof.
 intro k. split.
 - intros [xs [h [g f]]]. change (lengthOf xs<=k)%nat in h. change (5<=k)%nat.
   destruct (Nat.le_gt_cases (lengthOf xs) 4)as [e|e].
   + exfalso. exact (f (proj1 (little_law _ _ e) g)).
   + lia.
 - intro h. exists Five. split;[exact h|]. split;[exact (proj1 five_law)|exact (proj2 limit_law)].
Qed.

Theorem corner_law : CornerLaw.
Proof.
 split.
 - intro f. pose proof (proj2 (little_law noneN Kiss (Nat.le_refl _)) f)as v. vm_compute in v. discriminate.
 - apply (proj1 (little_law yesN Kiss (Nat.le_refl _))). vm_compute. reflexivity.
Qed.

Theorem square_law : SquareLaw.
Proof.
 split.
 - intro f. pose proof (proj2 (little_law noneN Square (Nat.le_refl _)) f)as v. vm_compute in v. discriminate.
 - intros w h. exact (flex_law w (0,0) (5,0) (5,5) (0,5) h (conj eq_refl eq_refl)).
Qed.
