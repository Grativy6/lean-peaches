From Stdlib Require Import Arith Lia List.
Import ListNotations.
Require Import RunNames LineItems Ticket.
Require TwoMore LedgerNumber TotalFirst.
Definition orig (i:nat) := nth i [7;2;6;2;6] 0.
Definition nowRow (i:nat) := nth i [1;4;6;3;4;4;1] 0.
Definition staying (i:nat) := nth i [1;2;2;0;1] 0.
Definition onceOnly (i:nat) := nth i [2;0;3;2;4] 0.
Definition twiceRow (i:nat) := nth i [0;4;0;1;0;1] 0.

Definition groups : Prop :=
allN (fun i => implies (ltN i five)
  (eqN (LedgerNumber.Slice (LedgerNumber.stock five orig nowRow) i) (counts0 i)))
.

Definition ledgerLaw : Prop :=
both (TwoMore.Ledger five orig nowRow staying onceOnly twiceRow)
  (both (eqN (TwoMore.Low five orig nowRow) four)
  (both (eqN (TwoMore.High five orig nowRow) 8)
  (both (eqN (LedgerNumber.Whole (LedgerNumber.stock five orig nowRow)) 35) groups)))
.

Definition indexLaw : Prop :=
both (ltN 29 (LedgerNumber.Whole (LedgerNumber.stock five orig nowRow)))
  (both (ltN 9 (counts0 two))
  (both (LedgerNumber.eqRow (LedgerNumber.page (LedgerNumber.Catalog (LedgerNumber.stock five orig nowRow) zero) 29)
                (LedgerNumber.page (LedgerNumber.Catalog (LedgerNumber.stock five orig nowRow) three) 9))
     (LedgerNumber.Matches five twiceRow
       (LedgerNumber.Named five orig nowRow
         (LedgerNumber.page (LedgerNumber.Catalog (LedgerNumber.stock five orig nowRow) three) 9)))))
.

Definition firstLaw : Prop :=
both (TotalFirst.Pay five six counts0 limits0)
  (both (TotalFirst.Code five six counts0 limits0 widths0 codes0)
  (both (eqN (TotalFirst.Word widths0 codes0 two 9) 9)
  (both (eqN (TotalFirst.minus six (widths0 two)) two)
  (both (eqN (addN (TwoMore.Low five orig nowRow) two) six)
  (both (eqN (TotalFirst.Tail widths0 two 9) 9)
     (allN (fun j => implies (ltN j five)
       (iffP (eqN (TotalFirst.Head widths0 j 9) (codes0 j)) (eqN two j)))))))))
.

Theorem desk_ledger : ledgerLaw.
Proof.
  split.
  - split;[reflexivity|]. split.
    + intros i hi. change (i<=5) in hi.
      destruct i as [|[|[|[|[|[|i]]]]]];try reflexivity;lia.
    + split;[reflexivity|]. split;[|reflexivity].
      intros i hi. change (i<5) in hi. destruct i as [|[|[|[|[|i]]]]];try reflexivity;lia.
  - split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
    intros i hi. change (i<5) in hi. destruct i as [|[|[|[|[|i]]]]];try reflexivity;lia.
Qed.

Theorem desk_index : indexLaw.
Proof.
  split;[change (29<35);lia|]. split;[change (9<10);lia|]. split;[reflexivity|].
  intros i hi. change (i<=5) in hi. destruct i as [|[|[|[|[|[|i]]]]]];try reflexivity;lia.
Qed.

Theorem desk_stop : firstLaw.
Proof.
  split;[exact lower_0|]. split;[exact code_0|].
  split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
  exact (proj1 (proj2 (proj2 (proj2 (proj2 word_0))))).
Qed.
