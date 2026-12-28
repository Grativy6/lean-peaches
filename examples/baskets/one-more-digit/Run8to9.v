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

Definition r8to9Old :=
  deck (pairI 168807676060 (-17324129054))
    (pairI 168839996838 (-17310896742))
    (pairI 168918086248 (-17278943470))
    (pairI 168996250196 (-17246983732))
    (pairI 169028637842 (-17233748074)).

Definition r8to9Fine :=
  deck (pairI 1688076760610 (-173241290550))
    (pairI 1688399968370 (-173108967410))
    (pairI 1689180862490 (-172789434710))
    (pairI 1689962501950 (-172469837310))
    (pairI 1690286378430 (-172337480750)).

Definition r8to9Book :=
  book 10 r8to9Old r8to9Fine.

Definition r8to9Calibration :=
  calB 100000000 10 125422460 1464281294940 4999687846600 8535492318420 9999700114850 r8to9Old r8to9Fine.

Theorem r8to9_grid : r8to9Calibration = true.
Proof. vm_compute. reflexivity. Qed.

Theorem r8to9_frame : soundFile r8to9Fine.
Proof. unfold soundFile,steady,check5,convex,positiveT,bothI,sideI. repeat split;vm_compute;reflexivity. Qed.

Theorem r8to9_class : bothOK r8to9Fine 10 r8to9Book = true.
Proof. vm_compute. reflexivity. Qed.

Theorem r8to9_count : size r8to9Book = 1024%nat /\ total negativeLead r8to9Book = 1%nat.
Proof. split;vm_compute;reflexivity. Qed.

Theorem r8to9_minimum : Price r8to9Fine 10 r8to9Book.
Proof. exact (price_law (answer_law r8to9_frame r8to9_class)). Qed.

Theorem r8to9_choose {u:Deck} (h:In u r8to9Book) : Wins r8to9Fine u <-> negativeLead u = true.
Proof. exact (exact_law r8to9_frame r8to9_class h). Qed.
