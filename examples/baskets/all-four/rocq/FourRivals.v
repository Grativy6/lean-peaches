From Stdlib Require Import ZArith Reals Lra Lia.
Require Import ClockAlgebra ClockRank Crossings FourSigns ImageForm ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents SwapY.
Open Scope R_scope.
Local Abbreviation K := R.
Local Abbreviation Q := (Quad R).
Local Abbreviation mkQ := (ClockAlgebra.mkQ R).
Local Abbreviation qa := (ClockAlgebra.qa R).
Local Abbreviation qb := (ClockAlgebra.qb R).
Local Abbreviation qc := (ClockAlgebra.qc R).
Local Abbreviation val := (ClockAlgebra.val R Rplus Rmult).
Local Abbreviation p1 := (ClockAlgebra.p1 R Rplus Rmult).
Local Abbreviation p2 := (ClockAlgebra.p2 R Rplus Rmult).
Local Abbreviation p3 := (ClockAlgebra.p3 R Rplus Rmult).
Local Abbreviation p4 := (ClockAlgebra.p4 R Rplus Rmult).
Local Abbreviation m0 := (ClockAlgebra.m0 R Rmult).
Local Abbreviation m1 := (ClockAlgebra.m1 R Rplus Rmult).
Local Abbreviation m2 := (ClockAlgebra.m2 R Rplus Rmult).
Local Abbreviation m3 := (ClockAlgebra.m3 R Rplus Rmult).
Local Abbreviation m4 := (ClockAlgebra.m4 R Rmult).
Local Abbreviation mix := (ClockAlgebra.mix R Rmult Rminus).

Local Abbreviation cast := IZR.

Local Abbreviation perp := (ImageForm.perp R Rmult Rminus).
Local Abbreviation volume := (ImageForm.volume R Rplus Rmult Rminus).
Local Abbreviation area := (ImageForm.area R Rplus Rmult Rminus).
Local Abbreviation pairing := (ImageForm.pairing R Rplus Rmult Rminus).
Local Abbreviation equation := (ImageForm.equation R Rplus Rmult Rminus).
Local Abbreviation fullDet := (ImageForm.fullDet R Rplus Rmult Rminus).
Local Abbreviation partDisc := (ImageForm.partDisc R Rplus Rmult Rminus).
Local Abbreviation slopeGap := (ImageForm.slopeGap R Rplus Rmult Rminus).



Theorem cells_law (n:nat) (g:(8<=n)%nat) (h:(n<=11)%nat) :
    Cell n 1054186551%Z /\
    Cell n 10114714089%Z /\
    Cell n 19173288953%Z /\
    Cell n 28229911823%Z /\
    Cell n 37284583379%Z /\
    Cell n 46337304302%Z /\
    Cell n 55388075272%Z /\
    Cell n 64436896968%Z /\
    Cell n 73483770071%Z /\
    Cell n 82528695258%Z /\
    Cell n 91571673208%Z /\
    Cell n 15635037511%Z /\
    Cell n 37763958558%Z /\
    Cell n 59891637174%Z /\
    Cell n 82018068332%Z.
Proof.
  assert (z:n=8%nat \/ n=9%nat \/ n=10%nat \/ n=11%nat) by lia.
  destruct z as [u|[u|[u|u]]];subst n.
  - repeat apply conj.
    + exists 1054187%Z. split;vm_compute;congruence.
    + exists 10114714%Z. split;vm_compute;congruence.
    + exists 19173289%Z. split;vm_compute;congruence.
    + exists 28229912%Z. split;vm_compute;congruence.
    + exists 37284583%Z. split;vm_compute;congruence.
    + exists 46337304%Z. split;vm_compute;congruence.
    + exists 55388075%Z. split;vm_compute;congruence.
    + exists 64436897%Z. split;vm_compute;congruence.
    + exists 73483770%Z. split;vm_compute;congruence.
    + exists 82528695%Z. split;vm_compute;congruence.
    + exists 91571673%Z. split;vm_compute;congruence.
    + exists 15635038%Z. split;vm_compute;congruence.
    + exists 37763959%Z. split;vm_compute;congruence.
    + exists 59891637%Z. split;vm_compute;congruence.
    + exists 82018068%Z. split;vm_compute;congruence.
  - repeat apply conj.
    + exists 10541866%Z. split;vm_compute;congruence.
    + exists 101147141%Z. split;vm_compute;congruence.
    + exists 191732890%Z. split;vm_compute;congruence.
    + exists 282299118%Z. split;vm_compute;congruence.
    + exists 372845834%Z. split;vm_compute;congruence.
    + exists 463373043%Z. split;vm_compute;congruence.
    + exists 553880753%Z. split;vm_compute;congruence.
    + exists 644368970%Z. split;vm_compute;congruence.
    + exists 734837701%Z. split;vm_compute;congruence.
    + exists 825286953%Z. split;vm_compute;congruence.
    + exists 915716732%Z. split;vm_compute;congruence.
    + exists 156350375%Z. split;vm_compute;congruence.
    + exists 377639586%Z. split;vm_compute;congruence.
    + exists 598916372%Z. split;vm_compute;congruence.
    + exists 820180683%Z. split;vm_compute;congruence.
  - repeat apply conj.
    + exists 105418655%Z. split;vm_compute;congruence.
    + exists 1011471409%Z. split;vm_compute;congruence.
    + exists 1917328895%Z. split;vm_compute;congruence.
    + exists 2822991182%Z. split;vm_compute;congruence.
    + exists 3728458338%Z. split;vm_compute;congruence.
    + exists 4633730430%Z. split;vm_compute;congruence.
    + exists 5538807527%Z. split;vm_compute;congruence.
    + exists 6443689697%Z. split;vm_compute;congruence.
    + exists 7348377007%Z. split;vm_compute;congruence.
    + exists 8252869526%Z. split;vm_compute;congruence.
    + exists 9157167321%Z. split;vm_compute;congruence.
    + exists 1563503751%Z. split;vm_compute;congruence.
    + exists 3776395856%Z. split;vm_compute;congruence.
    + exists 5989163717%Z. split;vm_compute;congruence.
    + exists 8201806833%Z. split;vm_compute;congruence.
  - repeat apply conj.
    + exists 1054186551%Z. split;vm_compute;congruence.
    + exists 10114714089%Z. split;vm_compute;congruence.
    + exists 19173288953%Z. split;vm_compute;congruence.
    + exists 28229911823%Z. split;vm_compute;congruence.
    + exists 37284583379%Z. split;vm_compute;congruence.
    + exists 46337304302%Z. split;vm_compute;congruence.
    + exists 55388075272%Z. split;vm_compute;congruence.
    + exists 64436896968%Z. split;vm_compute;congruence.
    + exists 73483770071%Z. split;vm_compute;congruence.
    + exists 82528695258%Z. split;vm_compute;congruence.
    + exists 91571673208%Z. split;vm_compute;congruence.
    + exists 15635037511%Z. split;vm_compute;congruence.
    + exists 37763958558%Z. split;vm_compute;congruence.
    + exists 59891637174%Z. split;vm_compute;congruence.
    + exists 82018068332%Z. split;vm_compute;congruence.
Qed.

Theorem altXWindows_law :
    Window originX altX 1 1054186551%Z /\
    Window originX altX 3 10114714089%Z /\
    Window originX altX 5 19173288953%Z /\
    Window originX altX 7 28229911823%Z /\
    Window originX altX 9 37284583379%Z /\
    Window originX altX 11 46337304302%Z /\
    Window originX altX 13 55388075272%Z /\
    Window originX altX 15 64436896968%Z /\
    Window originX altX 17 73483770071%Z /\
    Window originX altX 19 82528695258%Z /\
    Window originX altX 21 91571673208%Z.
Proof.
  unfold Window,swing,originX,base,altX,altD,ClockAlgebra.val.
  cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd].
  repeat split;first [lra|lia].
Qed.

Theorem altXMatches_law (n:nat) (g:(8<=n)%nat) (h:(n<=11)%nat) :
    forall w:K, XWall w -> Agrees n originX altX altD w.
Proof.
  destruct (cells_law n g h) as [x1 [x3 [x5 [x7 [x9 [x11 [x13 [x15 [x17 [x19 [x21 [_ [_ [_ _]]]]]]]]]]]]]].
  destruct altXWindows_law as [l1 [l3 [l5 [l7 [l9 [l11 [l13 [l15 [l17 [l19 l21]]]]]]]]]].
  intros w z. destruct z as [u|[u|[u|[u|[u|[u|[u|[u|[u|[u|u]]]]]]]]]];subst w.
  - exact (SwapY.lower_law n _ _ _ _ x1 l1).
  - exact (SwapY.lower_law n _ _ _ _ x3 l3).
  - exact (SwapY.lower_law n _ _ _ _ x5 l5).
  - exact (SwapY.lower_law n _ _ _ _ x7 l7).
  - exact (SwapY.lower_law n _ _ _ _ x9 l9).
  - exact (SwapY.lower_law n _ _ _ _ x11 l11).
  - exact (SwapY.lower_law n _ _ _ _ x13 l13).
  - exact (SwapY.lower_law n _ _ _ _ x15 l15).
  - exact (SwapY.lower_law n _ _ _ _ x17 l17).
  - exact (SwapY.lower_law n _ _ _ _ x19 l19).
  - exact (SwapY.lower_law n _ _ _ _ x21 l21).
Qed.

Theorem omit9Windows_law :
    Window originY omit9 11 37763958558%Z /\
    Window originY omit9 13 59891637174%Z /\
    Window originY omit9 15 82018068332%Z.
Proof.
  unfold Window,swing,originY,base,omit9,altD,ClockAlgebra.val.
  cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd].
  repeat split;first [lra|lia].
Qed.

Theorem omit9Matches_law (n:nat) (g:(8<=n)%nat) (h:(n<=11)%nat) :
    Agrees n originY omit9 altD 11 /\
    Agrees n originY omit9 altD 13 /\
    Agrees n originY omit9 altD 15.
Proof.
  destruct (cells_law n g h) as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [y11 [y13 y15]]]]]]]]]]]]]].
  destruct omit9Windows_law as [l11 [l13 l15]].
  repeat apply conj.
  - exact (SwapY.lower_law n _ _ _ _ y11 l11).
  - exact (SwapY.lower_law n _ _ _ _ y13 l13).
  - exact (SwapY.lower_law n _ _ _ _ y15 l15).
Qed.

Theorem omit11Windows_law :
    Window originY omit11 9 15635037511%Z /\
    Window originY omit11 13 59891637174%Z /\
    Window originY omit11 15 82018068332%Z.
Proof.
  unfold Window,swing,originY,base,omit11,altD,ClockAlgebra.val.
  cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd].
  repeat split;first [lra|lia].
Qed.

Theorem omit11Matches_law (n:nat) (g:(8<=n)%nat) (h:(n<=11)%nat) :
    Agrees n originY omit11 altD 9 /\
    Agrees n originY omit11 altD 13 /\
    Agrees n originY omit11 altD 15.
Proof.
  destruct (cells_law n g h) as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [y9 [_ [y13 y15]]]]]]]]]]]]]].
  destruct omit11Windows_law as [l9 [l13 l15]].
  repeat apply conj.
  - exact (SwapY.lower_law n _ _ _ _ y9 l9).
  - exact (SwapY.lower_law n _ _ _ _ y13 l13).
  - exact (SwapY.lower_law n _ _ _ _ y15 l15).
Qed.

Theorem omit13Windows_law :
    Window originY omit13 9 15635037511%Z /\
    Window originY omit13 11 37763958558%Z /\
    Window originY omit13 15 82018068332%Z.
Proof.
  unfold Window,swing,originY,base,omit13,altD,ClockAlgebra.val.
  cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd].
  repeat split;first [lra|lia].
Qed.

Theorem omit13Matches_law (n:nat) (g:(8<=n)%nat) (h:(n<=11)%nat) :
    Agrees n originY omit13 altD 9 /\
    Agrees n originY omit13 altD 11 /\
    Agrees n originY omit13 altD 15.
Proof.
  destruct (cells_law n g h) as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [y9 [y11 [_ y15]]]]]]]]]]]]]].
  destruct omit13Windows_law as [l9 [l11 l15]].
  repeat apply conj.
  - exact (SwapY.lower_law n _ _ _ _ y9 l9).
  - exact (SwapY.lower_law n _ _ _ _ y11 l11).
  - exact (SwapY.lower_law n _ _ _ _ y15 l15).
Qed.

Theorem omit15Windows_law :
    Window originY omit15 9 15635037511%Z /\
    Window originY omit15 11 37763958558%Z /\
    Window originY omit15 13 59891637174%Z.
Proof.
  unfold Window,swing,originY,base,omit15,altD,ClockAlgebra.val.
  cbn [ClockAlgebra.mkQ ClockAlgebra.qa ClockAlgebra.qb ClockAlgebra.qc fst snd].
  repeat split;first [lra|lia].
Qed.

Theorem omit15Matches_law (n:nat) (g:(8<=n)%nat) (h:(n<=11)%nat) :
    Agrees n originY omit15 altD 9 /\
    Agrees n originY omit15 altD 11 /\
    Agrees n originY omit15 altD 13.
Proof.
  destruct (cells_law n g h) as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [y9 [y11 [y13 _]]]]]]]]]]]]]].
  destruct omit15Windows_law as [l9 [l11 l13]].
  repeat apply conj.
  - exact (SwapY.lower_law n _ _ _ _ y9 l9).
  - exact (SwapY.lower_law n _ _ _ _ y11 l11).
  - exact (SwapY.lower_law n _ _ _ _ y13 l13).
Qed.
