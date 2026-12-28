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

Definition r7to10Old :=
  deck (pairI 16880868596 (-1732371552))
    (pairI 16884074774 (-1731058938))
    (pairI 16891883024 (-1727863914))
    (pairI 16899522870 (-1724740126))
    (pairI 16902735430 (-1723427252)).

Definition r7to10Fine :=
  deck (pairI 16880868597000 (-1732371553000))
    (pairI 16884074773000 (-1731058937000))
    (pairI 16891883025000 (-1727863915000))
    (pairI 16899522869000 (-1724740125000))
    (pairI 16902735431000 (-1723427253000)).

Definition r7to10Book :=
  book 1000 r7to10Old r7to10Fine.

Definition r7to10Calibration :=
  calB 10000000 1000 45882792291 1498291260676 5033357318844 8489302964155 9941682797583 r7to10Old r7to10Fine.

Theorem r7to10_grid : r7to10Calibration = true.
Proof. vm_compute. reflexivity. Qed.

Theorem r7to10_frame : soundFile r7to10Fine.
Proof. unfold soundFile,steady,check5,convex,positiveT,bothI,sideI. repeat split;vm_compute;reflexivity. Qed.

Theorem r7to10_class : bothOK r7to10Fine 10 r7to10Book = true.
Proof. vm_compute. reflexivity. Qed.

Theorem r7to10_count : size r7to10Book = 1024%nat /\ total negativeLead r7to10Book = 1%nat.
Proof. split;vm_compute;reflexivity. Qed.

Theorem r7to10_minimum : Price r7to10Fine 10 r7to10Book.
Proof. exact (price_law (answer_law r7to10_frame r7to10_class)). Qed.

Theorem r7to10_choose {u:Deck} (h:In u r7to10Book) : Wins r7to10Fine u <-> negativeLead u = true.
Proof. exact (exact_law r7to10_frame r7to10_class h). Qed.
