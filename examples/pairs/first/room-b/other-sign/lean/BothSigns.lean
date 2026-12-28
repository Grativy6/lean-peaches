import SignReport
open Stripes.Binary Stripes.Expansion
noncomputable section
set_option maxHeartbeats 3000000

namespace BothSigns

def iffP (a b : Prop) := a ↔ b
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def either (a b : Prop) := a ∨ b
def negP (a : Prop) := ¬a
def allN (f : Nat → Prop) := ∀ i, f i
def nextN (a : Nat) := a+1
abbrev Num := Nat
def allI (P : Num → Prop) := ∀ x, P x
def someI (P : Num → Prop) := ∃ x, P x
def equal (a b : Num) := a=b
def different (a b : Num) := a≠b
def leI (a b : Num) := a ≤ b
def side (b : Num) := b ≤ 1
def mirror := Mirror
def aligned (m y z : Num) := y+z=3*2^(m-6)
def choose := Ends.select
def address := Ends.address
def full (count : Num → Num) (m y : Num) :=
  count (address m y 0) = address m y 0 ∧ count (address m y 1) = address m y 1
def onCounts (P : (Num → Num) → Prop) := P fun k => (Window.Roots.places k).card
def pays := Surplus.pays
def firstZero (k : Nat) := Surplus.discarded k%2=0
def nextMatch (k : Nat) := Surplus.discarded k%4=2*(Surplus.previous k%2)
def guards := Surplus.previous 22%2=0 ∧ Surplus.discarded 22%4=2
def earlierReport := Ends.documented Ends.priorMarks
def finalReport := Ends.documented Ends.finalMarks
def priorReport := earlierReport ∧ control.testBit 8388604=true ∧
  control.testBit 8388605=true ∧ control.testBit 8388606=true
def fitsEarlier := Ends.admits control precisionBits
def fitsSomeDepth (m : Num) := ∃ d, correctAt control d ∧ Ends.admits control d m
def works := Ends.canPay

def OriginalPairLaw : Prop :=
onCounts (fun count => allI (fun m => allI (fun y => allI (fun z =>
  implies (leI 28 m) (implies (mirror m y) (implies (mirror m z)
    (implies (aligned m y z) (either (full count m y) (full count m z)))))))))

def ChosenLaw : Prop :=
onCounts (fun count => allI (fun m => allI (fun y => allI (fun z =>
  implies (leI 28 m) (implies (mirror m y) (implies (mirror m z)
    (implies (aligned m y z) (full count m (choose m y z)))))))))

def ExactlyTwoLaw : Prop :=
allI (fun m => implies (leI 28 m) (someI (fun y => someI (fun z =>
  both (different y z) (both (aligned m y z) (allI (fun x =>
    iffP (mirror m x) (either (equal x y) (equal x z)))))))))

def IdentityLaw : Prop :=
allI (fun m => allI (fun n => allI (fun y => allI (fun z => allI (fun b => allI (fun c =>
  implies (leI 28 m) (implies (leI 28 n) (implies (mirror m y) (implies (mirror n z)
    (implies (side b) (implies (side c) (implies (equal (address m y b) (address n z c))
      (both (equal m n) (both (equal y z) (equal b c)))))))))))))))

def ThreeLaw : Prop :=
allN (fun k => pays k 3)

def FourLaw : Prop :=
allN (fun k => iffP (pays (nextN k) 4) (firstZero k))

def FiveLaw : Prop :=
allN (fun k => iffP (pays (nextN k) 5) (nextMatch k))

def GuardLaw : Prop :=
implies guards (both (pays 23 4) (negP (pays 23 5)))

def EarlierLaw : Prop :=
implies earlierReport (onCounts (fun count => allI (fun m => allI (fun y =>
  implies (leI 28 m) (implies (leI m 12000000) (implies (mirror m y) (full count m y)))))))

def LongerLaw : Prop :=
implies guards (implies finalReport (onCounts (fun count => allI (fun m => allI (fun y =>
  implies (leI 28 m) (implies (leI m 12582825) (implies (mirror m y) (full count m y))))))))

def FormerLaw : Prop :=
implies priorReport (allI (fun m => implies (leI 64 m)
  (iffP (fitsEarlier m) (leI m 12582816))))

def LastLaw : Prop :=
implies guards (implies finalReport (allI (fun m => implies (leI 64 m)
  (iffP (fitsSomeDepth m) (leI m 12582825)))))

def PriceLaw : Prop :=
implies finalReport (allI (fun m => allI (fun budget => implies (leI 12000000 m)
  (iffP (works m budget) (both (leI 64 budget) (leI m 12582825))))))

theorem original_pair_law : OriginalPairLaw := by
  intro m y z late first second eq
  exact Stripes.Binary.pair_full late first second eq

theorem chosen_law : ChosenLaw := by
  intro m y z late first second eq
  exact Ends.named late first second eq

theorem exactly_two_law : ExactlyTwoLaw := by
  intro m late
  exact Ends.pair_data late

theorem identity_law : IdentityLaw := by
  intro m n y z b c l r one two lo hi eq
  exact Ends.unique l r one two lo hi eq

theorem three_law : ThreeLaw := by
  exact Surplus.three

theorem four_law : FourLaw := by
  exact Surplus.four

theorem five_law : FiveLaw := by
  exact Surplus.five

theorem guard_law : GuardLaw := by
  intro _
  exact Surplus.through_guards

theorem earlier_law : EarlierLaw := by
  intro _ m y late cap ok
  exact Stripes.Binary.through_twelve_million late cap ok

theorem longer_law : LongerLaw := by
  intro _ _ m y late cap ok
  exact Ends.good late cap ok

theorem former_law : FormerLaw := by
  intro _ m late
  exact Ends.former late

theorem last_law : LastLaw := by
  intro _ _ m late
  exact Ends.last_possible late

theorem price_law : PriceLaw := by
  intro _ m budget past
  exact Ends.exact_price past

end BothSigns
