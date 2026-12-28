import Display10
namespace LostEntry
open Window.Digit
abbrev Row := BinarySlices.Ticket.Model
def A : Row := 0
def B : Row := 1
def C : Row := 2
def allN (p : Nat → Prop) := ∀ n,p n
def allW (p : Weights → Prop) := ∀ w,p w
def allH (p : Hint → Prop) := ∀ h,p h
def allR (p : Row → Prop) := ∀ i,p i
def given (p q : Prop) := p → q
def both (p q : Prop) := p ∧ q
def deny (p : Prop) := ¬p
def iffP (p q : Prop) := p ↔ q
def eqN (i j : Nat) := i=j
def leN (i j : Nat) := i≤j
def ltN (i j : Nat) := i<j
def eqR (i j : Row) := i=j
def isN (i j : Nat) := decide (i=j)
def andB (a b : Bool) := a && b
def orB (a b : Bool) := a || b
def pick (b : Bool) (x y : Nat) := if b then x else y
def modN (i j : Nat) := i%j
def power (k : Nat) := 2^k
def trit := Seven.trit
def ink := Seven.ink
abbrev Tape := List Nat
def empty : List Nat := []
def addD (x : Nat) (xs : List Nat) := x::xs
def displays (w : Weights) (xs : List Nat) := table w=xs

def standard : Tape :=
  addD 0 (addD 0 (addD 1 (addD 1 (addD 7 (addD 7 (addD 3 (addD 3 (addD 9 (addD 9 empty)))))))))

def pairA : Tape :=
  addD 0 (addD 0 (addD 1 (addD 1 (addD 3 (addD 3 (addD 0 (addD 1 (addD 10 (addD 10 empty)))))))))

def pairB : Tape :=
  addD 0 (addD 0 (addD 10 (addD 10 (addD 0 (addD 1 (addD 3 (addD 3 (addD 1 (addD 1 empty)))))))))

def tariff : Nat → Nat → Nat → Nat → Nat :=
  fun a b c d =>
    pick (andB (andB (isN a b) (isN b c)) (isN c d)) 20
      (pick (andB (isN a c) (isN b d)) 15
        (pick (orB (andB (isN a b) (isN c d)) (andB (isN a d) (isN b c))) 12 19))

def stopAt : Nat → Nat :=
  fun m => pick (isN (modN m 10) 2) 4 2

def OriginalLaw : Prop :=
  allN (fun k => given (leN 1 k) (allR (fun i => allR (fun j =>
    given (eqN (trit (power k) i) (trit (power k) j)) (eqR i j)))))

def FloorLaw : Prop :=
  allN (fun q => allW (fun w => allN (fun m =>
    given (ltN 0 q) (given (clean q w m) (leN 3 q)))))

def PhotoLaw : Prop :=
  both (eqN (trit 16 A) 1) (both (eqN (trit 16 B) 2) (eqN (trit 16 C) 0))

def DamageLaw : Prop :=
  both (present 16 A 0) (both (present 16 B 1) (both (present 16 C 3)
    (both (eqN (modN (after ink 16 A 0) 3) 1) (both (eqN (modN (after ink 16 B 1) 3) 1)
      (eqN (modN (after ink 16 C 3) 3) 1)))))

def FailureLaw : Prop :=
  deny (distinct 3 ink)

def ReductionLaw : Prop :=
  allN (fun q => allW (fun w => iffP (distinct q w) (safe q w)))

def WorksLaw : Prop :=
  distinct 20 price

def MinimalLaw : Prop :=
  allN (fun q => given (ltN 0 q) (allW (fun w => given (distinct q w) (leN 20 q))))

def ExamplesLaw : Prop :=
  both (displays price standard) (both (displays (adjacentMaker 1) pairA)
    (displays (adjacentMaker 0) pairB))

def CompleteLaw : Prop :=
  allN (fun k => given (leN 1 k) (clean 20 price (power k)))

def OptionalLaw : Prop :=
  plan 20 silent fixed

def OppositeLaw : Prop :=
  plan 15 flag informed

def AdjacentLaw : Prop :=
  plan 12 bestBit adjacentMaker

def SeparateLaw : Prop :=
  plan 19 lonely isolated

def FullLaw : Prop :=
  plan 12 reveal precise

def BlindPriceLaw : Prop :=
  allN (fun u => iffP (budget silent u) (leN 20 u))

def PairPriceLaw : Prop :=
  allN (fun u => iffP (budget flag u) (leN 15 u))

def BestPriceLaw : Prop :=
  allN (fun u => iffP (budget bestBit u) (leN 12 u))

def AlonePriceLaw : Prop :=
  allN (fun u => iffP (budget lonely u) (leN 19 u))

def FullPriceLaw : Prop :=
  allN (fun u => iffP (budget reveal u) (leN 12 u))

def AllHintsLaw : Prop :=
  allH (fun t => given (binary t) (allN (fun u =>
    iffP (budget t u) (leN (tariff (t 2) (t 4) (t 8) (t 6)) u))))

def CutLaw : Prop :=
  allN (fun m => given (leN 2 m) (given (phase (modN m 10)) (allN (fun b =>
    iffP (collisionAt m b) (leN (stopAt m) b)))))

def SixLaw : Prop :=
  both (deny (collisionAt 16 1)) (collisionAt 16 2)

def SevenLaw : Prop :=
  both (deny (collisionAt 32 3)) (collisionAt 32 4)

theorem original_law : OriginalLaw := by
  exact fun _ p _ _ h => Seven.one_trit p h

theorem floor_law : FloorLaw := by
  exact fun _ w m p => clean_floor w m p

theorem photo_law : PhotoLaw := by
  exact photo

theorem damage_law : DamageLaw := by
  exact collision

theorem failure_law : FailureLaw := by
  exact old_fails

theorem reduction_law : ReductionLaw := by
  exact reduction

theorem works_law : WorksLaw := by
  exact works

theorem minimal_law : MinimalLaw := by
  exact fun _ h => minimal h

theorem examples_law : ExamplesLaw := by
  exact examples

theorem complete_law : CompleteLaw := by
  exact fun _ p _ _ h => complete _ p h

theorem optional_law : OptionalLaw := by
  exact no_hint

theorem opposite_law : OppositeLaw := by
  exact one_hint

theorem adjacent_law : AdjacentLaw := by
  exact pair_plan

theorem separate_law : SeparateLaw := by
  exact three_plan

theorem full_law : FullLaw := by
  exact full_hint

theorem blind_price_law : BlindPriceLaw := by
  exact triple_price

theorem pair_price_law : PairPriceLaw := by
  exact pair_price

theorem best_price_law : BestPriceLaw := by
  exact adjacent

theorem alone_price_law : AlonePriceLaw := by
  exact one_out

theorem full_price_law : FullPriceLaw := by
  exact full_price

theorem all_hints_law : AllHintsLaw := by
  intro t b u
  have h := all_bits t b u
  rw [diagram] at h
  exact h

theorem cut_law : CutLaw := by
  intro m l p b
  have h := cuts l p b
  by_cases e : m%10=2 <;> simpa [limit,stopAt,leN,iffP,isN,modN,pick,e] using h

theorem six_law : SixLaw := by
  have h := cuts (by decide : 2≤16) (by unfold phase;decide)
  exact ⟨fun b => (by decide : ¬limit 16≤1) ((h 1).mp b),(h 2).mpr (by decide)⟩

theorem seven_law : SevenLaw := by
  have h := cuts (by decide : 2≤32) (by unfold phase;decide)
  exact ⟨fun b => (by decide : ¬limit 32≤3) ((h 3).mp b),(h 4).mpr (by decide)⟩

end LostEntry
