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

Definition r7to9Old :=
  deck (pairI 16880868596 (-1732371552))
    (pairI 16884074774 (-1731058938))
    (pairI 16891883024 (-1727863914))
    (pairI 16899522870 (-1724740126))
    (pairI 16902735430 (-1723427252)).

Definition r7to9Fine :=
  deck (pairI 1688086859700 (-173237155300))
    (pairI 1688407477300 (-173105893700))
    (pairI 1689188302500 (-172786391500))
    (pairI 1689952286900 (-172474012500))
    (pairI 1690273543100 (-172342725300)).

Definition r7to9Book :=
  book 100 r7to9Old r7to9Fine.

Definition r7to9Calibration :=
  calB 10000000 100 45882792291 1498291260676 5033357318844 8489302964155 9941682797583 r7to9Old r7to9Fine.

Theorem r7to9_grid : r7to9Calibration = true.
Proof. vm_compute. reflexivity. Qed.

Theorem r7to9_frame : soundFile r7to9Fine.
Proof. unfold soundFile,steady,check5,convex,positiveT,bothI,sideI. repeat split;vm_compute;reflexivity. Qed.

Theorem r7to9_class : bothOK r7to9Fine 10 r7to9Book = true.
Proof. vm_compute. reflexivity. Qed.

Theorem r7to9_count : size r7to9Book = 1024%nat /\ total negativeLead r7to9Book = 1%nat.
Proof. split;vm_compute;reflexivity. Qed.

Theorem r7to9_minimum : Price r7to9Fine 10 r7to9Book.
Proof. exact (price_law (answer_law r7to9_frame r7to9_class)). Qed.

Theorem r7to9_choose {u:Deck} (h:In u r7to9Book) : Wins r7to9Fine u <-> negativeLead u = true.
Proof. exact (exact_law r7to9_frame r7to9_class h). Qed.
