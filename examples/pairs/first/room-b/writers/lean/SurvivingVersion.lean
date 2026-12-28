import Lawmarker
noncomputable section

namespace SurvivingVersion

def eqN (a b : Nat) := a = b
def ltN (a b : Nat) := a < b
def leN (a b : Nat) := a ≤ b
def eqB (a b : Bool) := a = b
def iffP (a b : Prop) := a ↔ b
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def negP (a : Prop) := ¬a
def allN (f : Nat → Prop) := ∀ i, f i
def allSet (f : (Nat → Prop) → Prop) := ∀ s, f s
def allMask (f : (Nat → Bool) → Prop) := ∀ s, f s
def someN (f : Nat → Prop) := ∃ i, f i
def nextN (a : Nat) := a+1
def zero := 0
def retained (a : Nat → Bool) (t : Nat) := Lawmarker.Author.anchor a t
def fromVersion (j i : Nat) : Bool := decide (j ≤ i)

def Changed : (Nat → Prop) → (Nat → Bool) → Nat → Prop :=
fun p a t => both (p t) (negP (p (retained a t)))

def Enough : (Nat → Prop) → Nat → (Nat → Prop) → Prop :=
fun p t log => allMask (fun a => allMask (fun b =>
  implies (allN (fun i => implies (ltN i t) (implies (log i) (eqB (a i) (b i)))))
          (iffP (Changed p a t) (Changed p b t))))

def Suffix : (Nat → Prop) → Nat → (Nat → Prop) → Prop :=
fun p t log => implies (p t) (allN (fun i => implies (ltN i t)
  (implies (someN (fun j => both (leN j (nextN i)) (negP (iffP (p j) (p zero)))))
           (log i))))

def RangeLaw : Prop :=
allMask (fun a => allN (fun t => leN (retained a t) t))

def SuffixStartLaw : Prop :=
allN (fun j => allN (fun t => implies (leN j t) (eqN (retained (fromVersion j) t) j)))

def SuffixLaw : Prop :=
allSet (fun p => allN (fun t => allSet (fun log => iffP (Enough p t log) (Suffix p t log))))

def RejectedLaw : Prop :=
allSet (fun p => allN (fun t => implies (negP (p t))
  (Enough p t (fun _i => ltN zero zero))))

theorem range_law : RangeLaw := by
  exact Lawmarker.Author.anchor_le

theorem suffix_start_law : SuffixStartLaw := by
  exact Lawmarker.Author.anchor_suffix

theorem suffix_law : SuffixLaw := by
  exact Lawmarker.Author.suffix_iff

theorem rejected_law : RejectedLaw := by
  intro p t no a b _
  exact ⟨fun h => (no h.1).elim, fun h => (no h.1).elim⟩

end SurvivingVersion
