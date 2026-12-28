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

Definition r8to10Old :=
  deck (pairI 168807676060 (-17324129054))
    (pairI 168839996838 (-17310896742))
    (pairI 168918086248 (-17278943470))
    (pairI 168996250196 (-17246983732))
    (pairI 169028637842 (-17233748074)).

Definition r8to10Fine :=
  deck (pairI 16880767606100 (-1732412905500))
    (pairI 16883999683700 (-1731089674100))
    (pairI 16891808624900 (-1727894347100))
    (pairI 16899625019500 (-1724698373100))
    (pairI 16902863784300 (-1723374807500)).

Definition r8to10Book :=
  book 100 r8to10Old r8to10Fine.

Definition r8to10Calibration :=
  calB 100000000 100 125422460 1464281294940 4999687846600 8535492318420 9999700114850 r8to10Old r8to10Fine.

Theorem r8to10_grid : r8to10Calibration = true.
Proof. vm_compute. reflexivity. Qed.

Theorem r8to10_frame : soundFile r8to10Fine.
Proof. unfold soundFile,steady,check5,convex,positiveT,bothI,sideI. repeat split;vm_compute;reflexivity. Qed.

Theorem r8to10_class : bothOK r8to10Fine 10 r8to10Book = true.
Proof. vm_compute. reflexivity. Qed.

Theorem r8to10_count : size r8to10Book = 1024%nat /\ total negativeLead r8to10Book = 1%nat.
Proof. split;vm_compute;reflexivity. Qed.

Theorem r8to10_minimum : Price r8to10Fine 10 r8to10Book.
Proof. exact (price_law (answer_law r8to10_frame r8to10_class)). Qed.

Theorem r8to10_choose {u:Deck} (h:In u r8to10Book) : Wins r8to10Fine u <-> negativeLead u = true.
Proof. exact (exact_law r8to10_frame r8to10_class h). Qed.
