From Stdlib Require Import ZArith Reals Lra Lia Bool List.
Require Import Guard Sweep BandCases Tilt Limit Agreement Decisions Windows.
Import ListNotations.
Open Scope R_scope.
Local Abbreviation K := R.
Local Abbreviation Inside := (inside R Rle IZR).
Local Abbreviation Fits := (inBand R Rle IZR).
Local Abbreviation Locus := (Guard.Certified R 0 Rplus Rmult Rminus Rlt).
Local Abbreviation turn := (Guard.turn R Rmult Rminus).
Local Abbreviation lead := (Guard.lead R Rmult Rminus).
Open Scope Z_scope.

Definition r9to11Old :=
  deck (pairI 1688076733132 (-173241301800))
    (pairI 1688400010524 (-173108950156))
    (pairI 1689180930960 (-172789406702))
    (pairI 1689962510546 (-172469833798))
    (pairI 1690286444638 (-172337453696)).

Definition r9to11Fine :=
  deck (pairI 168807673313300 (-17324130180100))
    (pairI 168840001052300 (-17310895015500))
    (pairI 168918093096100 (-17278940670300))
    (pairI 168996251054500 (-17246983379700))
    (pairI 169028644463898 (-17233745369700)).

Definition r9to11Book :=
  book 100 r9to11Old r9to11Fine.

Definition r9to11Calibration :=
  calB 1000000000 100 927840 1464472218010 4999997710630 8535531182120 9999999385800 r9to11Old r9to11Fine.

Theorem r9to11_grid : r9to11Calibration = true.
Proof. vm_compute. reflexivity. Qed.

Theorem r9to11_frame : soundFile r9to11Fine.
Proof. unfold soundFile,steady,check5,convex,positiveT,bothI,sideI. repeat split;vm_compute;reflexivity. Qed.

Theorem r9to11_class : bothOK r9to11Fine 6 r9to11Book = true.
Proof. vm_compute. reflexivity. Qed.

Theorem r9to11_count : size r9to11Book = 512%nat /\ total negativeLead r9to11Book = 39%nat.
Proof. split;vm_compute;reflexivity. Qed.

Theorem r9to11_minimum : Price r9to11Fine 6 r9to11Book.
Proof. exact (price_law (answer_law r9to11_frame r9to11_class)). Qed.

Theorem r9to11_choose {u:Deck} (h:In u r9to11Book) : Wins r9to11Fine u <-> negativeLead u = true.
Proof. exact (exact_law r9to11_frame r9to11_class h). Qed.
