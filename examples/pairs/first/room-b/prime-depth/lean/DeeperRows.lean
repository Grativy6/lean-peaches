import NextPower
open PrimeWorkshop.NextPower
noncomputable section

namespace DeeperRows

def ltN (a b : Nat) := a < b
def leN (a b : Nat) := a ≤ b
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def allN (f : Nat → Prop) := ∀ i, f i
def nextN (a : Nat) := a+1
abbrev Rows := Finset Nat
def anyS (p : Rows → Prop) := ∀ s, p s
def someS (p : Rows → Prop) := ∃ s, p s
def valid (s : Rows) := Roster s
def sameReadings (s : Rows) (k : Nat) (t : Rows) (d : Nat) := Same (row s k) s t d
def anchorsSet : Rows := {2,3}
def sizeOfSet (s : Rows) := s.card
def subsetOf (a b : Rows) := a ⊆ b
def sameSet (a b : Rows) := a=b

def Two : Rows → Nat → Prop :=
fun s k => sameReadings s k anchorsSet k

def Minimum : Rows → Nat → Prop :=
fun s k => anyS (fun t => implies (sameReadings s k t k) (leN 2 (sizeOfSet t)))

def All : Rows → Nat → Prop :=
fun s k => anyS (fun t => implies (subsetOf t s)
  (implies (sameReadings s k t (nextN k)) (sameSet t s)))

def EnoughLaw : Prop :=
anyS (fun s => implies (valid s) (allN (fun k => Two s k)))

def NeededLaw : Prop :=
anyS (fun s => implies (valid s) (allN (fun k =>
  implies (ltN 0 k) (Minimum s k))))

def EveryLaw : Prop :=
anyS (fun s => implies (valid s) (allN (fun k => All s k)))

def JumpLaw : Prop :=
allN (fun n => allN (fun k => implies (ltN 0 k) (someS (fun s =>
  both (valid s) (both (leN n (sizeOfSet s)) (both (subsetOf anchorsSet s)
   (both (Two s k) (both (Minimum s k) (All s k)))))))))

theorem enough_law : EnoughLaw := by
  intro s h k
  exact PrimeWorkshop.NextPower.through h k

theorem needed_law : NeededLaw := by
  intro s h k pos t ok
  exact PrimeWorkshop.NextPower.two_needed h pos ok

theorem every_law : EveryLaw := by
  intro s h k t sub ok
  exact PrimeWorkshop.NextPower.every h sub ok

theorem jump_law : JumpLaw := by
  intro n k pos
  exact PrimeWorkshop.NextPower.jump n k pos

end DeeperRows
