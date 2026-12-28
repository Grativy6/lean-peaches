From Stdlib Require Import Arith Bool List ZArith Lia.
Import ListNotations.
Require Import SunflowerGaps OneBend Frames Shelter ThreeOnOne Threshold TwoEdges BoxTurn FlatFour DecideFour Receipts Fifth FineGrid.
Local Open Scope Z_scope.

Definition sixtyTwo : nat :=
plus two (prod (plus two yesN) (prod (plus two two) (plus (plus two two) yesN)))
.

Definition twentyThree : nat :=
plus (plus two yesN) (prod (plus two two) (plus (plus two two) yesN))
.

Definition Field62 : Field :=
first (pt (-202) (-67))
  (first (pt (-236) (-150))
  (first (pt (-249) 168)
  (first (pt (-336) (-208))
  (first (pt (-145) (-160))
  (first (pt (-306) 234)
  (first (pt (-253) (-241))
  (first (pt (-175) 220)
  (first (pt (-551) (-70))
  (first (pt (-408) 246)
  (first (pt (-238) 293)
  (first (pt (-510) 228)
  (first (pt (-92) 242)
  (first (pt (-349) 321)
  (first (pt 14 85)
  (first (pt (-177) (-330))
  (first (pt 34 (-94))
  (first (pt 47 (-196))
  (first (pt 79 158)
  (first (pt (-645) (-238))
  (first (pt (-332) (-426))
  (first (pt 24 (-288))
  (first (pt 131 80)
  (first (pt (-168) (-434))
  (first (pt 132 (-186))
  (first (pt 112 (-289))
  (first (pt (-546) (-437))
  (first (pt (-383) (-513))
  (first (pt 114 327)
  (first (pt (-203) (-533))
  (first (pt 99 426)
  (first (pt (-378) 578)
  (first (pt (-262) 625)
  (first (pt 325 16)
  (first (pt (-238) (-622))
  (first (pt (-468) 598)
  (first (pt 292 242)
  (first (pt 165 (-458))
  (first (pt (-349) 661)
  (first (pt 369 199)
  (first (pt 385 (-190))
  (first (pt (-179) (-721))
  (first (pt 115 615)
  (first (pt 367 307)
  (first (pt 69 (-650))
  (first (pt 441 (-100))
  (first (pt 482 (-180))
  (first (pt 276 (-586))
  (first (pt 150 (-711))
  (first (pt (-6) (-797))
  (first (pt 569 34)
  (first (pt 528 336)
  (first (pt (-74) 850)
  (first (pt 356 615)
  (first (pt 363 (-621))
  (first (pt (-71) (-887))
  (first (pt 239 (-758))
  (first (pt 623 (-35))
  (first (pt 647 88)
  (first (pt 660 (-118))
  (first (pt 398 690)
  (first (pt 635 (-320))
  (bare))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
.

Definition Peaks : Field :=
first (pt (-336) (-208))
  (first (pt (-253) (-241))
  (first (pt (-177) (-330))
  (first (pt 47 (-196))
  (first (pt (-645) (-238))
  (first (pt (-332) (-426))
  (first (pt 24 (-288))
  (first (pt (-168) (-434))
  (first (pt 112 (-289))
  (first (pt (-546) (-437))
  (first (pt (-383) (-513))
  (first (pt (-203) (-533))
  (first (pt (-238) (-622))
  (first (pt 165 (-458))
  (first (pt (-179) (-721))
  (first (pt 69 (-650))
  (first (pt 276 (-586))
  (first (pt 150 (-711))
  (first (pt (-6) (-797))
  (first (pt 363 (-621))
  (first (pt (-71) (-887))
  (first (pt 239 (-758))
  (first (pt 635 (-320))
  (bare)))))))))))))))))))))))
.

Definition West : Spot :=
pt (-236) (-150)
.

Definition East : Spot :=
pt 132 (-186)
.

Definition Inner : Spot :=
pt (-145) (-160)
.

Definition DecoyA : Spot :=
pt 165 (-458)
.

Definition DecoyC : Spot :=
pt 69 (-650)
.

Definition DecoyP : Spot :=
pt (-6) (-797)
.

Definition SamePoint : Spot -> Spot -> bool :=
fun a b => andB (SameZ (xx a) (xx b)) (SameZ (yy a) (yy b))
.

Definition SameThree : Spot -> Spot -> Spot -> Spot -> Spot -> Spot -> bool :=
fun a c p r s t => andB (SamePoint a r) (andB (SamePoint c s) (SamePoint p t))
.

Definition Needle : Spot -> Spot -> Spot -> bool :=
fun c a p => andB (Live (Area c a p)) (SameZ (Area c a p) (Length1 c a))
.

Definition Keep : Spot -> Spot -> Spot -> bool :=
fun a b p => andB (Live (Area a b p)) (smaller (Length1 a b) (Area a b p))
.

Definition Options : Spot -> Spot -> Spot -> Mask :=
fun c a p b => andB (Keep a b p) (Keep b c p)
.

Definition AllNeedles : bool :=
every Field62 (fun c => every Field62 (fun a => every Field62 (fun p =>
  orB (notB (Needle c a p)) (orB (SameThree c a p East West Inner)
    (SameThree c a p DecoyC DecoyA DecoyP)))))
.

Definition NeedlesLaw : Prop :=
yes AllNeedles
.

Definition EnoughLaw : Prop :=
both (yes (Needle East West Inner)) (yes (Needle DecoyC DecoyA DecoyP))
.

Definition MaskLaw : Prop :=
yes (every Field62 (fun b => notB (Options DecoyC DecoyA DecoyP b)))
.

Definition ListLaw : Prop :=
both (yes (every Field62 (fun b =>
    orB (andB (Options East West Inner b) (inMask Peaks b)) (andB (notB (Options East West Inner b)) (notB (inMask Peaks b))))))
   (both (yes (every Peaks (inMask Field62))) (both (same (lengthOf Field62) sixtyTwo) (same (lengthOf Peaks) twentyThree)))
.

Theorem enough_law : EnoughLaw.
Proof. split;vm_compute;reflexivity. Qed.

Theorem list_law : ListLaw.
Proof. repeat split;vm_compute;reflexivity. Qed.

Theorem mask_law : MaskLaw.
Proof. vm_compute. reflexivity. Qed.

Theorem needles_law : NeedlesLaw.
Proof. vm_compute. reflexivity. Qed.
