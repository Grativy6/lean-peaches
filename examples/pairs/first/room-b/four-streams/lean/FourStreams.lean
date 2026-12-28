import WhichSide
open Window.K Window.Turn Window.Warning Window.EvenRoot
noncomputable section
set_option exponentiation.threshold 4096
set_option maxRecDepth 16384

namespace FourStreams

def eqN (a b : Nat) := a = b
def leN (a b : Nat) := a ≤ b
def iffP (a b : Prop) := a ↔ b
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def either (a b : Prop) := a ∨ b
def negP (a : Prop) := ¬a
def allN (f : Nat → Prop) := ∀ i, f i
abbrev Index := Nat
def allI (f : Index → Prop) := ∀ i, f i
def leI (i j : Index) := i≤j
def eqI (i j : Index) := i=j
def costs (k n : Nat) := k.factorial*ways n k ≤ (n+1)^k
def price (n k : Nat) := Extra n k
def early (n : Nat) (u : Index) := n.log2<u
def single (n k : Nat) := n=2*k+1
def inputsA :=
  EarlySignal.Report (word 9 0 (digits 9 25)) 30 48946543 0 ∧
  EarlySignal.Report (word 9 1 (digits 9 25)) 26 183432127 0
def inputsB :=
  EarlySignal.Report (word 10 0 (digits 10 25)) 32 147848581 1 ∧
  EarlySignal.Report (word 10 1 (digits 10 25)) 27 60971821 1
def onlyRun := ∀ i : Nat, EarlySignal.Run panel i 32 → i=147848581
def fitsA (c : Nat) := EarlySignal.Depth 9 c
def fitsB (c : Nat) := EarlySignal.Depth 10 c
def budget := EarlySignal.Safe
def clears := EarlySignal.SafeEverywhere
def looks := EarlySignal.Test
def bills (m j c s : Nat) := 2^(64+c) ∣ word m j (s+64)+1
def defined (m c s d : Nat) := c≤s ∧ d≤64 ∧ s+d≤digits m 25

def CountLaw : Prop :=
allN (fun k => allN (fun n => implies (leN k n) (costs k n)))

def OriginalLaw : Prop :=
implies inputsA (implies inputsB (allN (fun n => allN (fun k =>
  implies (either (eqN k 18) (eqN k 20)) (implies (early n 33554432)
    (iffP (price n k) (single n k)))))))

def FactorLaw : Prop :=
both (fitsA 11) (fitsB 27)

def BeforeLaw : Prop :=
implies inputsB (both (looks 10 0 0 187695771 32)
  (negP (looks 10 0 27 187695771 0)))

def MovedLaw : Prop :=
implies inputsB (both (looks 10 0 27 187695798 5)
  (negP (looks 10 0 27 187695798 6)))

def OnlyLaw : Prop :=
implies inputsB (implies onlyRun (allI (fun s =>
  iffP (looks 10 0 27 s 5) (eqI s 187695798))))

def ForceLaw : Prop :=
allN (fun m => allI (fun j => allI (fun c => allI (fun s => allI (fun d =>
  implies (defined m c s d) (implies (bills m j c s) (looks m j c s d)))))))

def EvenALaw : Prop :=
implies inputsA (allI (fun d => iffP (clears 9 0 11 d) (leI 20 d)))

def OddALaw : Prop :=
implies inputsA (allI (fun d => iffP (clears 9 1 11 d) (leI 16 d)))

def EvenBLaw : Prop :=
implies inputsB (allI (fun d => iffP (clears 10 0 27 d) (leI 6 d)))

def OddBLaw : Prop :=
implies inputsB (allI (fun d => iffP (clears 10 1 27 d) (leI 1 d)))

def BudgetALaw : Prop :=
allI (fun u => iffP (budget 9 11 0 52 u) (leI u 33554443))

def BudgetBLaw : Prop :=
allI (fun u => iffP (budget 10 27 1 61 u) (leI u 33554444))

def ExtraALaw : Prop :=
implies inputsA (allN (fun n => implies (early n 33554443)
  (iffP (price n 18) (eqN n 37))))

def ExtraBLaw : Prop :=
implies inputsB (allN (fun n => implies (early n 33554444)
  (iffP (price n 20) (eqN n 41))))

theorem count_law : CountLaw := by
  exact EarlySignal.count

theorem original_law : OriginalLaw := by
  intro _ _ n k choice small
  exact Window.EvenRoot.both n k choice (cap_by_length small)

theorem factor_law : FactorLaw := by
  exact ⟨EarlySignal.depth18,EarlySignal.depth20⟩

theorem before_law : BeforeLaw := by
  intro _
  refine ⟨?_,EarlySignal.before⟩
  have h : ∀ s, s=187695771 → looks 10 0 0 s 32 := by
    rintro _ rfl;exact EarlySignal.old_place
  exact h _ rfl

theorem moved_law : MovedLaw := by
  intro _
  refine ⟨EarlySignal.moved_place,?_⟩
  have h : ∀ d, d=6 → ¬looks 10 0 27 187695798 d := by
    rintro _ rfl;exact EarlySignal.after
  exact h _ rfl

theorem only_law : OnlyLaw := by
  intro _ _
  exact EarlySignal.unique_at_five

theorem force_law : ForceLaw := by
  intro m j c s d ok h
  exact EarlySignal.forced ok.1 ok.2.1 ok.2.2 h

theorem even_alaw : EvenALaw := by
  intro _
  exact EarlySignal.min18_0

theorem odd_alaw : OddALaw := by
  intro _
  exact EarlySignal.min18_1

theorem even_blaw : EvenBLaw := by
  intro _
  exact EarlySignal.min20_0

theorem odd_blaw : OddBLaw := by
  intro _
  exact EarlySignal.min20_1

theorem budget_alaw : BudgetALaw := by
  exact EarlySignal.cost18

theorem budget_blaw : BudgetBLaw := by
  exact EarlySignal.cost20

theorem extra_alaw : ExtraALaw := by
  intro _
  exact EarlySignal.hit18

theorem extra_blaw : ExtraBLaw := by
  intro _
  exact EarlySignal.hit20

end FourStreams
