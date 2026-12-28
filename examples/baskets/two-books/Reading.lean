import Directory

namespace Kept

def allN (f : Nat → Prop) := ∀ n, f n
def allBooks (f : Plan → Prop) := ∀ c, f c
def anyBook (f : Plan → Prop) := ∃ c, f c
def given (p q : Prop) := p → q
def both (p q : Prop) := p ∧ q
def iffP (p q : Prop) := p ↔ q
def denied (p : Prop) := ¬ p
def same (i j : Nat) := i = j
def member (i : Nat) (xs : List Nat) := i ∈ xs
def atLeastSeven (n : Nat) := 7 ≤ n
def zero := 0
def two := 2
def four := 4
def eight := 8
def thirtyFour := 34
def ForcedLaw : Prop :=
allBooks (fun a => allBooks (fun b =>
  given (Via eight a) (given (Via thirtyFour b) (Dispute catalog a b zero two))))

def SingletonLaw : Prop :=
allN (fun u => allN (fun v =>
  iffP (anyBook (fun a => anyBook (fun b =>
    both (Via eight a) (both (Via thirtyFour b)
      (allN (fun k => allN (fun t =>
        iffP (Dispute catalog a b k t) (both (same k u) (same t v)))))))))
  (both (same u zero) (same v two))))

def OwnersLaw : Prop :=
allBooks (fun a => allBooks (fun b =>
  given (Via eight a) (given (Via thirtyFour b)
    (given (allN (fun k => allN (fun t =>
      given (Dispute catalog a b k t) (both (same k zero) (same t two)))))
      (both (PriceHit a thirtyFour) (PriceHit b eight))))))

def SevenLaw : Prop :=
allN (fun i => iffP (Possible i) (member i seven))

def WidthLaw : Prop :=
allN (fun k => iffP (Carries k) (atLeastSeven k))

def ThreeBitsLaw : Prop :=
both (Carries eight) (denied (Carries four))

theorem forcedLaw : ForcedLaw := fun _ _ => fixedSlip registerOK
theorem singletonLaw : SingletonLaw := sharedExact
theorem ownersLaw : OwnersLaw := fun _ _ => loneOwner
theorem sevenLaw : SevenLaw := alternatives
theorem widthLaw : WidthLaw := numberOfCodes
theorem threeBitsLaw : ThreeBitsLaw := width
end Kept
