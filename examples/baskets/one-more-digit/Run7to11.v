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

Definition r7to11Old :=
  deck (pairI 16880868596 (-1732371552))
    (pairI 16884074774 (-1731058938))
    (pairI 16891883024 (-1727863914))
    (pairI 16899522870 (-1724740126))
    (pairI 16902735430 (-1723427252)).

Definition r7to11Fine :=
  deck (pairI 168808685970000 (-17323715530000))
    (pairI 168840747730000 (-17310589370000))
    (pairI 168918830250000 (-17278639150000))
    (pairI 168995228690000 (-17247401250000))
    (pairI 169027354310000 (-17234272530000)).

Definition r7to11Book :=
  book 10000 r7to11Old r7to11Fine.

Definition r7to11Calibration :=
  calB 10000000 10000 45882792291 1498291260676 5033357318844 8489302964155 9941682797583 r7to11Old r7to11Fine.

Theorem r7to11_grid : r7to11Calibration = true.
Proof. vm_compute. reflexivity. Qed.

Theorem r7to11_frame : soundFile r7to11Fine.
Proof. unfold soundFile,steady,check5,convex,positiveT,bothI,sideI. repeat split;vm_compute;reflexivity. Qed.

Theorem r7to11_class : bothOK r7to11Fine 5 r7to11Book = true.
Proof. vm_compute. reflexivity. Qed.

Theorem r7to11_count : size r7to11Book = 1024%nat /\ total negativeLead r7to11Book = 160%nat.
Proof. split;vm_compute;reflexivity. Qed.

Theorem r7to11_minimum : Price r7to11Fine 5 r7to11Book.
Proof. exact (price_law (answer_law r7to11_frame r7to11_class)). Qed.

Theorem r7to11_choose {u:Deck} (h:In u r7to11Book) : Wins r7to11Fine u <-> negativeLead u = true.
Proof. exact (exact_law r7to11_frame r7to11_class h). Qed.
