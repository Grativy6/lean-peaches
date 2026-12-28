import Keep
namespace Kept
def allN (f : Nat → Prop) := ∀ n, f n
def implies (p q : Prop) := p → q
def both (p q : Prop) := p ∧ q
def either (p q : Prop) := p ∨ q
def deny (p : Prop) := ¬ p
def iffP (p q : Prop) := p ↔ q
def eqN (i j : Nat) := i = j
def leN (i j : Nat) := i ≤ j
def inScope (p : Nat) := 7 ≤ p ∧ p ≤ 101
def existsPlan (f : Plan → Prop) := ∃ c, f c
def zero := 0
def eight := 8
def thirtyFour := 34
def lastIndex := 101
def eighteen := 18
def widthTwo := 2
def widthFour := 4
def within (b k : Nat) := 2^(b-1) < k ∧ k+1 ≤ 2^b
def StageLaw : Prop :=
allN (fun p => allN (fun k => implies (inScope p)
  (iffP (existsPlan (fun c => both (Proper c p) (both (Keeps c) (Fits c p k))))
    (leN (price p) k))))

def LockLaw : Prop :=
allN (fun e => iffP (Room e) (either (eqN e eight) (eqN e thirtyFour)))

def StopLaw : Prop :=
deny (Room zero)

def FullLaw : Prop :=
allN (fun k => iffP
  (existsPlan (fun c => both (Proper c lastIndex) (both (Keeps c) (Fits c lastIndex k))))
  (leN eighteen k))

def BitLaw : Prop :=
both (within widthTwo (price eight)) (within widthFour (price thirtyFour))

theorem stageLaw : StageLaw := fun _ _ bound => single bound.1 bound.2
theorem lockLaw : LockLaw := onlyTwo
theorem stopLaw : StopLaw := noPerfect
theorem fullLaw : FullLaw := fullPrice
theorem bitLaw : BitLaw := noExtraBit
end Kept
