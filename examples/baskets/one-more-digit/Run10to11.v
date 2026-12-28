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

Definition r10to11Old :=
  deck (pairI 16880895341022 (-1732360602256))
    (pairI 16884573122074 (-1730854948120))
    (pairI 16892326401470 (-1727682563884))
    (pairI 16899062208580 (-1724928415492))
    (pairI 16902736132750 (-1723426966260)).

Definition r10to11Fine :=
  deck (pairI 168808953410226 (-17323606022570))
    (pairI 168845731220732 (-17308549481190))
    (pairI 168923264014710 (-17276825638850))
    (pairI 168990622085790 (-17249284154910))
    (pairI 169027361327508 (-17234269662610)).

Definition r10to11Book :=
  book 10 r10to11Old r10to11Fine.

Definition r10to11Calibration :=
  calB 10000000000 10 58000000000 1724000000000 5234000000000 8281000000000 9942000000000 r10to11Old r10to11Fine.

Theorem r10to11_grid : r10to11Calibration = true.
Proof. vm_compute. reflexivity. Qed.

Theorem r10to11_frame : soundFile r10to11Fine.
Proof. unfold soundFile,steady,check5,convex,positiveT,bothI,sideI. repeat split;vm_compute;reflexivity. Qed.

Theorem r10to11_class : bothOK r10to11Fine 4 r10to11Book = true.
Proof. vm_compute. reflexivity. Qed.

Theorem r10to11_count : size r10to11Book = 128%nat /\ total negativeLead r10to11Book = 27%nat.
Proof. split;vm_compute;reflexivity. Qed.

Theorem r10to11_minimum : Price r10to11Fine 4 r10to11Book.
Proof. exact (price_law (answer_law r10to11_frame r10to11_class)). Qed.

Theorem r10to11_choose {u:Deck} (h:In u r10to11Book) : Wins r10to11Fine u <-> negativeLead u = true.
Proof. exact (exact_law r10to11_frame r10to11_class h). Qed.
