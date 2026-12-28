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

Definition r8to11Old :=
  deck (pairI 168807676060 (-17324129054))
    (pairI 168839996838 (-17310896742))
    (pairI 168918086248 (-17278943470))
    (pairI 168996250196 (-17246983732))
    (pairI 169028637842 (-17233748074)).

Definition r8to11Fine :=
  deck (pairI 168807676061000 (-17324129055000))
    (pairI 168839996837000 (-17310896741000))
    (pairI 168918086249000 (-17278943471000))
    (pairI 168996250195002 (-17246983731000))
    (pairI 169028637843000 (-17233748075000)).

Definition r8to11Book :=
  book 1000 r8to11Old r8to11Fine.

Definition r8to11Calibration :=
  calB 100000000 1000 125422460 1464281294940 4999687846600 8535492318420 9999700114850 r8to11Old r8to11Fine.

Theorem r8to11_grid : r8to11Calibration = true.
Proof. vm_compute. reflexivity. Qed.

Theorem r8to11_frame : soundFile r8to11Fine.
Proof. unfold soundFile,steady,check5,convex,positiveT,bothI,sideI. repeat split;vm_compute;reflexivity. Qed.

Theorem r8to11_class : bothOK r8to11Fine 5 r8to11Book = true.
Proof. vm_compute. reflexivity. Qed.

Theorem r8to11_count : size r8to11Book = 512%nat /\ total negativeLead r8to11Book = 54%nat.
Proof. split;vm_compute;reflexivity. Qed.

Theorem r8to11_minimum : Price r8to11Fine 5 r8to11Book.
Proof. exact (price_law (answer_law r8to11_frame r8to11_class)). Qed.

Theorem r8to11_choose {u:Deck} (h:In u r8to11Book) : Wins r8to11Fine u <-> negativeLead u = true.
Proof. exact (exact_law r8to11_frame r8to11_class h). Qed.
