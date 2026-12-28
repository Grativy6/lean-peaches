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

Definition r9to10Old :=
  deck (pairI 1688076733132 (-173241301800))
    (pairI 1688400010524 (-173108950156))
    (pairI 1689180930960 (-172789406702))
    (pairI 1689962510546 (-172469833798))
    (pairI 1690286444638 (-172337453696)).

Definition r9to10Fine :=
  deck (pairI 16880767331330 (-1732413018010))
    (pairI 16884000105230 (-1731089501550))
    (pairI 16891809309610 (-1727894067030))
    (pairI 16899625105450 (-1724698337970))
    (pairI 16902864446390 (-1723374536970)).

Definition r9to10Book :=
  book 10 r9to10Old r9to10Fine.

Definition r9to10Calibration :=
  calB 1000000000 10 927840 1464472218010 4999997710630 8535531182120 9999999385800 r9to10Old r9to10Fine.

Theorem r9to10_grid : r9to10Calibration = true.
Proof. vm_compute. reflexivity. Qed.

Theorem r9to10_frame : soundFile r9to10Fine.
Proof. unfold soundFile,steady,check5,convex,positiveT,bothI,sideI. repeat split;vm_compute;reflexivity. Qed.

Theorem r9to10_class : bothOK r9to10Fine 10 r9to10Book = true.
Proof. vm_compute. reflexivity. Qed.

Theorem r9to10_count : size r9to10Book = 1024%nat /\ total negativeLead r9to10Book = 1%nat.
Proof. split;vm_compute;reflexivity. Qed.

Theorem r9to10_minimum : Price r9to10Fine 10 r9to10Book.
Proof. exact (price_law (answer_law r9to10_frame r9to10_class)). Qed.

Theorem r9to10_choose {u:Deck} (h:In u r9to10Book) : Wins r9to10Fine u <-> negativeLead u = true.
Proof. exact (exact_law r9to10_frame r9to10_class h). Qed.
