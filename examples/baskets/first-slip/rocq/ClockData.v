From Stdlib Require Import ZArith Lia Ring.
Require Import TenGuard TenReports BorrowedDigit.
Open Scope Z_scope.
Definition Poly := (Zed*(Zed*Zed))%type.
Definition poly (a b c : Zed) : Poly := (a,(b,c)).
Definition pc (p : Poly) := fst p.
Definition pl (p : Poly) := fst (snd p).
Definition ps (p : Poly) := snd (snd p).

Definition unitTime : Zed :=
  1000000000000000.

Definition nominal (i : Zed) :=
  100000000000*i.

Definition windowSize : Zed :=
  19.

Definition coordX : Poly :=
  poly 1117906717836720 938082390840 220085019.

Definition coordY : Poly :=
  poly (-114726784278288) 652213807728 (-119305347).

Definition coordD : Poly :=
  poly 1324473818080 (-620267928) (-988036).

Definition shiftBy (p : Poly) (r : Zed) :=
  poly (pc p * unitTime * unitTime + pl p * unitTime * r + ps p * r * r)
       (pl p * unitTime + 2 * ps p * r) (ps p).

Definition curve (p : Poly) (i : Zed) :=
  shiftBy p (nominal i).

Definition combine (p q : Poly) (s t : Zed) :=
  poly (s*pc p+t*pc q) (s*pl p+t*pl q) (s*ps p+t*ps q).

Definition lowGap (p : Poly) (i c : Zed) :=
  combine (curve p i) (curve coordD i) (2*tenScale) (1-2*c).

Definition highGap (p : Poly) (i c : Zed) :=
  combine (curve coordD i) (curve p i) (1+2*c) (0-2*tenScale).

Definition critical : Poly :=
  lowGap coordY 9942 (zy readt).

Definition offset : Zed :=
  225856570179758560000000000000000000000.

Definition rate : Zed :=
  11967159282897872341179393600000000000.

Definition bow : Zed :=
  4088914826036653396.

Definition atI (p : Poly) (j : Zed) :=
  pc p+pl p*j+ps p*j*j.

Definition secure (p : Poly) :=
  bothI (strictI 0 (atI p (0-windowSize)))
    (bothI (strictI 0 (pc p - ps p*windowSize*windowSize))
           (strictI 0 (atI p windowSize))).

Definition steady (i : Zed) (p : XY Zed) :=
  bothI (secure (curve coordD i))
   (bothI (secure (lowGap coordX i (zx p))) (bothI (secure (highGap coordX i (zx p)))
   (bothI (secure (lowGap coordY i (zy p))) (secure (highGap coordY i (zy p)))))).

Definition safeFour : Prop :=
  bothI (steady 58 readp) (bothI (steady 1724 readq)
   (bothI (steady 5234 readr) (steady 8281 reads))).

Definition safeLast : Prop :=
  bothI (secure (curve coordD 9942)) (bothI (secure (lowGap coordX 9942 (zx readt)))
   (bothI (secure (highGap coordX 9942 (zx readt))) (bothI (secure (highGap coordY 9942 (zy readt)))
   (secure (lowGap coordY 9942 (zy readt-1)))))).

Definition adjacent : XY Zed :=
  intPair (zx readt) (zy readt - 1).

Definition edgeData : Prop :=
  bothI (eqI (pc critical) offset) (bothI (eqI (pl critical) rate)
   (bothI (eqI (ps critical) (0-bow)) (bothI (strictI (bow * windowSize) rate)
   (bothI (strictI 0 (atI critical (-18))) (strictI (atI critical (-19)) 0))))).

Definition insideI (f z : XY Zed) :=
  bothI (strictI (absI (zx z - stepI * zx f)) span)
        (strictI (absI (zy z - stepI * zy f)) span).

Definition interior (p q r s t : XY Zed) :=
  bothI (insideI readp p) (bothI (insideI readq q) (bothI (insideI readr r)
    (bothI (insideI reads s) (insideI adjacent t)))).

Definition mid (p : XY Zed) :=
  intPair (stepI * zx p) (stepI * zy p).

Definition ghost (p : XY Zed) (s : Zed) :=
  intPair (stepI * zx p + s) (stepI * zy p - s).

Definition cleanSet : Prop :=
  bothI (interior (mid readp) (mid readq) (mid readr) (mid reads) (mid adjacent))
   (bothI (validFit (mid readp) (mid readq) (mid readr) (mid reads) (mid adjacent))
          (strictI 0 (cut (mid readp) (mid readq) (mid readr) (mid reads) (mid adjacent)))).

Definition tiltedSet : Prop :=
  bothI (interior (ghost readp 7) (ghost readq (-7)) (ghost readr 7) (ghost reads (-7)) (ghost adjacent 7))
   (bothI (validFit (ghost readp 7) (ghost readq (-7)) (ghost readr 7) (ghost reads (-7)) (ghost adjacent 7))
   (strictI (cut (ghost readp 7) (ghost readq (-7)) (ghost readr 7) (ghost reads (-7)) (ghost adjacent 7)) 0)).

Theorem four_law : safeFour.
Proof. unfold safeFour,steady,secure,bothI,strictI. repeat split;vm_compute;reflexivity. Qed.

Theorem last_law : safeLast.
Proof. unfold safeLast,secure,bothI,strictI. repeat split;vm_compute;reflexivity. Qed.

Theorem edge_law : edgeData.
Proof. unfold edgeData,eqI,bothI,strictI. repeat split;vm_compute;reflexivity. Qed.

Theorem hyperbola_law : cleanSet.
Proof. unfold cleanSet,interior,insideI,validFit,eqI,bothI,strictI. repeat split;vm_compute;reflexivity. Qed.

Theorem ellipse_law : tiltedSet.
Proof. unfold tiltedSet,interior,insideI,validFit,eqI,bothI,strictI. repeat split;vm_compute;reflexivity. Qed.
