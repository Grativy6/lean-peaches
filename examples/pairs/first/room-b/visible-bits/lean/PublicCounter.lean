import Handoff
open Window.Warning.Lift

namespace PublicCounter

def eqN (a b : Nat) := a = b
def leN (a b : Nat) := a ≤ b
def iffP (a b : Prop) := a ↔ b
def both (a b : Prop) := a ∧ b
def allN (f : Nat → Prop) := ∀ i, f i
def plusN (a b : Nat) := a+b
def nextN (a : Nat) := a+1
def alone := Alone 16
def withCount := WithPublic 16
def agrees (b n m : Nat) := Trace 16 b n = Trace 16 b m
def pow (b : Nat) := 2^b
def residue (n p : Nat) := n % p

def CostLaw : Prop :=
allN (fun b => allN (fun k =>
  both (iffP (alone (nextN b) k) (leN (plusN 4 (nextN b)) k))
       (iffP (withCount (nextN b) k) (leN 4 k))))

def PeriodLaw : Prop :=
allN (fun b => allN (fun n => allN (fun m =>
  iffP (agrees (nextN b) n m)
       (eqN (residue n (pow (plusN 4 (nextN b)))) (residue m (pow (plusN 4 (nextN b))))))))

def EmptyLaw : Prop :=
both (alone 0 0) (withCount 0 0)

theorem cost_law : CostLaw := by
  exact Window.Warning.Lift.sixteen_costs

theorem period_law : PeriodLaw := by
  intro b n m
  exact Window.Warning.Lift.trace_iff 4 16 b n m (by decide) (by decide)

theorem empty_law : EmptyLaw := by
  exact Window.Warning.Lift.empty_view 16

end PublicCounter
