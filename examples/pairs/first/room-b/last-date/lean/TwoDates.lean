import DateCost
noncomputable section
open Pattern TwoEnds Arrival

namespace TwoDates

def leN (a b : Nat) := a ≤ b
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def negP (a : Prop) := ¬a
def allN (f : Nat → Prop) := ∀ i, f i
abbrev Model := Rates
def offered (w : Model) := present w 20 (capacity 20)
def anyModel (q : Model → Prop) := ∀ w, offered w → q w
def nonempty := ∃ w, offered w
def normalized (w : Model) :=
  (∀ i, i≤20 → w 21 i = if i=0 then Endpoints.amount 20 else 0) ∧
  w 21 21 = Endpoints.amount 20 ∧
  (∀ j, 21≤j → w (j+1) (j+1)=0)
def possibleAt (w : Model) (k m : Nat) := Arrival.possible k m 19 w (capacity 20)

def BaseLaw : Prop :=
both nonempty (anyModel normalized)

def EarlyLaw : Prop :=
anyModel (fun w => negP (possibleAt w 20 2))

def LateLaw : Prop :=
anyModel (fun w => allN (fun j => implies (leN 21 j)
  (both (possibleAt w j 2) (negP (possibleAt w j 3)))))

theorem base_law : BaseLaw := by
  constructor
  · exact TwoEnds.sharp 20
  intro w p
  have e := TwoEnds.total p.1 20
  rw [(Endpoints.tight p).2] at e
  refine ⟨fun i h => Endpoints.at_first p h, ?_, fun j l => Endpoints.no_new p (by decide) l⟩
  change w (20+1) (20+1) = Endpoints.amount 20
  norm_num [Endpoints.amount, TwoEnds.capacity] at e ⊢
  linarith

theorem early_law : EarlyLaw := by
  intro w p
  exact (DateCost.twenty_one p).1

theorem late_law : LateLaw := by
  intro w p
  exact (DateCost.twenty_one p).2

end TwoDates
