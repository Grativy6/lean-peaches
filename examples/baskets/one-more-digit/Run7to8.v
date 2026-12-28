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

Definition r7to8Old :=
  deck (pairI 16880868596 (-1732371552))
    (pairI 16884074774 (-1731058938))
    (pairI 16891883024 (-1727863914))
    (pairI 16899522870 (-1724740126))
    (pairI 16902735430 (-1723427252)).

Definition r7to8Fine :=
  deck (pairI 168808685970 (-17323715530))
    (pairI 168840747730 (-17310589370))
    (pairI 168918830250 (-17278639150))
    (pairI 168995228690 (-17247401250))
    (pairI 169027354310 (-17234272530)).

Definition r7to8Book :=
  book 10 r7to8Old r7to8Fine.

Definition r7to8Calibration :=
  calB 10000000 10 45882792291 1498291260676 5033357318844 8489302964155 9941682797583 r7to8Old r7to8Fine.

Theorem r7to8_grid : r7to8Calibration = true.
Proof. vm_compute. reflexivity. Qed.

Theorem r7to8_frame : soundFile r7to8Fine.
Proof. unfold soundFile,steady,check5,convex,positiveT,bothI,sideI. repeat split;vm_compute;reflexivity. Qed.

Theorem r7to8_class : bothOK r7to8Fine 10 r7to8Book = true.
Proof. vm_compute. reflexivity. Qed.

Theorem r7to8_count : size r7to8Book = 1024%nat /\ total negativeLead r7to8Book = 1%nat.
Proof. split;vm_compute;reflexivity. Qed.

Theorem r7to8_minimum : Price r7to8Fine 10 r7to8Book.
Proof. exact (price_law (answer_law r7to8_frame r7to8_class)). Qed.

Theorem r7to8_choose {u:Deck} (h:In u r7to8Book) : Wins r7to8Fine u <-> negativeLead u = true.
Proof. exact (exact_law r7to8_frame r7to8_class h). Qed.
