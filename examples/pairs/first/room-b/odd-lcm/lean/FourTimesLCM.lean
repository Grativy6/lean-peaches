import OddFrontier
open Window.K Window.Warning Window.Block

namespace FourTimesLCM

def eqN (a b : Nat) := a = b
def ltN (a b : Nat) := a < b
def leN (a b : Nat) := a ≤ b
def iffP (a b : Prop) := a ↔ b
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def allN (f : Nat → Prop) := ∀ i, f i
def someN (f : Nat → Prop) := ∃ i, f i
def timesN (a b : Nat) := a*b
def nextN (a : Nat) := a+1
def oddK (k : Nat) := Odd k
def warns (n k : Nat) := Extra n k
def total := ways
def power (a : Nat) := 2^a
def common (n : Nat) := Nat.lcmUpto n
def divides (a b : Nat) := a ∣ b

def Covers : Nat → Nat → Prop :=
fun k c => allN (fun n => implies (warns n k) (divides (nextN n) (timesN (common k) c)))

def Special : Nat → Prop :=
fun k => someN (fun d => eqN (nextN k) (power d))

def TriggerLaw : Prop :=
allN (fun n => allN (fun k =>
 iffP (warns n k) (both (ltN k n) (someN (fun b => eqN (total n k) (power b))))))

def MidLaw : Prop :=
allN (fun k => warns (nextN (timesN 2 k)) k)

def LocalLaw : Prop :=
allN (fun k => allN (fun c => implies (leN 3 k) (implies (oddK k)
 (iffP (Covers k c) (implies (Special k) (divides 4 c))))))

def UniformLaw : Prop :=
allN (fun c => iffP (allN (fun k => implies (leN 3 k) (implies (oddK k)
 (Covers k c)))) (divides 4 c))

theorem trigger_law : TriggerLaw := by
  exact Window.Warning.power_iff

theorem mid_law : MidLaw := by
  exact Window.Warning.halfway

theorem local_law : LocalLaw := by
  intro k c lo odd
  exact Window.Block.optimal_odd k c lo odd

theorem uniform_law : UniformLaw := by
  intro c
  constructor
  · intro allOdd
    exact (local_law 3 c (by unfold leN;decide) ⟨1,rfl⟩).mp
      (allOdd 3 (by unfold leN;decide) ⟨1,rfl⟩) ⟨2,rfl⟩
  intro four k lo odd
  exact (local_law k c lo odd).mpr (fun _ => four)

end FourTimesLCM
