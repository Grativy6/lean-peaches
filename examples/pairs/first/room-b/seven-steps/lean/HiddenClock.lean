import EEEOEEE

namespace HiddenClock

def eqN (a b : Nat) := a = b
def neN (a b : Nat) := a ≠ b
def eqB (a b : Bool) := a = b
def iffP (a b : Prop) := a ↔ b
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def allN (f : Nat → Prop) := ∀ i, f i
def allB (f : Bool → Prop) := ∀ i, f i
def someN (f : Nat → Prop) := ∃ i, f i
def plusN (a b : Nat) := a+b
def timesN (a b : Nat) := a*b
def yesB := true
def noB := false
def ran (p : Bool) (n z : Nat) := EEEOEEE.follow p n EEEOEEE.word = some z
def decoded (p : Bool) (n z : Nat) := EEEOEEE.recover z = some (p,n)

def OrdinaryLaw : Prop :=
allN (fun n => allN (fun z => iffP (ran noB n z)
  (someN (fun q => both (eqN n (plusN (timesN 64 q) 40)) (eqN z (plusN (timesN 3 q) 2))))))

def ShortcutLaw : Prop :=
allN (fun n => allN (fun z => iffP (ran yesB n z)
  (someN (fun q => both (eqN n (plusN (timesN 128 q) 40)) (eqN z (plusN (timesN 3 q) 1))))))

def RoundTripLaw : Prop :=
allB (fun p => allN (fun n => allN (fun z => iffP (ran p n z) (decoded p n z))))

def CommonLaw : Prop :=
allN (fun n => allN (fun z => implies (ran yesB n z)
  (both (ran noB n (timesN 2 z)) (neN z (timesN 2 z)))))

def FortyLaw : Prop :=
both (ran noB 40 2) (ran yesB 40 1)

def FinishLaw : Prop :=
allB (fun p => allN (fun n =>
  iffP (ran p n 137) (both (eqB p noB) (eqN n 2920))))

theorem ordinary_law : OrdinaryLaw := by
  exact EEEOEEE.ordinary

theorem shortcut_law : ShortcutLaw := by
  exact EEEOEEE.shortcut

theorem round_trip_law : RoundTripLaw := by
  exact EEEOEEE.round_trip

theorem common_law : CommonLaw := by
  exact EEEOEEE.same_letters

theorem forty_law : FortyLaw := by
  exact ⟨EEEOEEE.both_clocks.1,EEEOEEE.both_clocks.2.1⟩

theorem finish_law : FinishLaw := by
  exact EEEOEEE.finish137

end HiddenClock
