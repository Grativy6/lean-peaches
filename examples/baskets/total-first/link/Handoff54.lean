import Ticket
import LedgerNumber
open RunNames LineItems
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
def orig (i : Nat) : Nat := [7,2,6,2,6][i]?.getD 0
def nowRow (i : Nat) : Nat := [1,4,6,3,4,4,1][i]?.getD 0
def staying (i : Nat) : Nat := [1,2,2,0,1][i]?.getD 0
def onceOnly (i : Nat) : Nat := [2,0,3,2,4][i]?.getD 0
def twiceRow (i : Nat) : Nat := [0,4,0,1,0,1][i]?.getD 0

def groups : Prop :=
allN (fun i => implies (ltN i five)
  (eqN (LedgerNumber.Slice (LedgerNumber.stock five orig nowRow) i) (counts0 i)))

def ledgerLaw : Prop :=
both (TwoMore.Ledger five orig nowRow staying onceOnly twiceRow)
  (both (eqN (TwoMore.Low five orig nowRow) four)
  (both (eqN (TwoMore.High five orig nowRow) 8)
  (both (eqN (LedgerNumber.Whole (LedgerNumber.stock five orig nowRow)) 35) groups)))

def indexLaw : Prop :=
both (ltN 29 (LedgerNumber.Whole (LedgerNumber.stock five orig nowRow)))
  (both (ltN 9 (counts0 two))
  (both (LedgerNumber.eqRow (LedgerNumber.page (LedgerNumber.Catalog (LedgerNumber.stock five orig nowRow) zero) 29)
                (LedgerNumber.page (LedgerNumber.Catalog (LedgerNumber.stock five orig nowRow) three) 9))
     (LedgerNumber.Matches five twiceRow
       (LedgerNumber.Named five orig nowRow
         (LedgerNumber.page (LedgerNumber.Catalog (LedgerNumber.stock five orig nowRow) three) 9)))))

def firstLaw : Prop :=
both (TotalFirst.Pay five six counts0 limits0)
  (both (TotalFirst.Code five six counts0 limits0 widths0 codes0)
  (both (eqN (TotalFirst.Word widths0 codes0 two 9) 9)
  (both (eqN (TotalFirst.minus six (widths0 two)) two)
  (both (eqN (addN (TwoMore.Low five orig nowRow) two) six)
  (both (eqN (TotalFirst.Tail widths0 two 9) 9)
     (allN (fun j => implies (ltN j five)
       (iffP (eqN (TotalFirst.Head widths0 j 9) (codes0 j)) (eqN two j)))))))))

theorem desk_ledger : ledgerLaw := by
  refine ⟨⟨rfl,?_,rfl,?_,rfl⟩,rfl,rfl,rfl,?_⟩
  · intro i hi
    change i≤5 at hi
    have x : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
    rcases x with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  · intro i hi
    change i<5 at hi
    have x : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases x with rfl|rfl|rfl|rfl|rfl <;> rfl
  · intro i hi
    change i<5 at hi
    have x : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases x with rfl|rfl|rfl|rfl|rfl <;> rfl

theorem desk_index : indexLaw := by
  refine ⟨show 29<35 by decide,show 9<10 by decide,rfl,?_⟩
  intro i hi
  change i≤5 at hi
  have x : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases x with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem desk_stop : firstLaw := by
  exact ⟨lower_0,code_0,rfl,rfl,rfl,rfl,word_0.2.2.2.2.1⟩
