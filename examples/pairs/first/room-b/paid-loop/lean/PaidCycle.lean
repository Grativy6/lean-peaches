import PriceOfHonesty

namespace PaidCycle

def ltN (a b : Nat) := a < b
def leN (a b : Nat) := a ≤ b
def iffP (a b : Prop) := a ↔ b
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def allN (f : Nat → Prop) := ∀ i, f i
def someN (f : Nat → Prop) := ∃ i, f i
def plusN (a b : Nat) := a+b
def beforeN (a : Nat) := a-1
def zero := 0
def one := 1
def allTypes (f : Type → Prop) := ∀ T : Type, f T
def allAt (T : Type) (f : T → Prop) := ∀ x, f x
def someAt (T : Type) (f : T → Prop) := ∃ x, f x
def sameAt (T : Type) (x y : T) := x = y
def allLists (T : Type) (f : List T → Prop) := ∀ xs, f xs
def inList (T : Type) (x : T) (xs : List T) := x ∈ xs
def edgeSets (T : Type) (f : (T → Nat → T → Prop) → Prop) := ∀ e, f e
def someList (T : Type) (f : List T → Prop) := ∃ l, f l
def lengthOf (T : Type) (l : List T) := l.length
def noRepeats (T : Type) (l : List T) := l.Nodup
def run (T : Type) := @PriceOfHonesty.Run T
def route (T : Type) := @PriceOfHonesty.Route T

def Reach : ∀ T : Type, (T → Nat → T → Prop) → T → T → Prop :=
fun T e x y => someN (fun c => run T e x y c)

def Cover : ∀ T : Type, (T → Nat → T → Prop) → T → List T → Prop :=
fun T e s states => allAt T (fun x => implies (Reach T e s x) (inList T x states))

def Cap : ∀ T : Type, (T → Nat → T → Prop) → T → Prop :=
fun T e s => allAt T (fun x => allN (fun w => allAt T (fun y =>
  implies (Reach T e s x) (implies (e x w y) (leN w one)))))

def Paid : ∀ T : Type, (T → Nat → T → Prop) → T → Prop :=
fun T e s => someAt T (fun x => someAt T (fun y => someN (fun w =>
  both (Reach T e s x) (both (e x w y) (both (ltN zero w) (Reach T e y x))))))

def Cycle : ∀ T : Type, (T → Nat → T → Prop) → T → Prop :=
fun T e s => someAt T (fun x => someAt T (fun y => someN (fun w => someList T (fun l =>
  both (Reach T e s x) (both (e x w y) (both (ltN zero w)
    (both (route T e y x l) (noRepeats T l))))))))

def CycleLaw : Prop :=
allTypes (fun T => edgeSets T (fun e => allAt T (fun s =>
  iffP (Paid T e s) (Cycle T e s))))

def PumpLaw : Prop :=
allTypes (fun T => edgeSets T (fun e => allAt T (fun s =>
  implies (Paid T e s) (allN (fun b => someAt T (fun y => someN (fun c =>
    both (run T e s y c) (ltN b c))))))))

def ExactLaw : Prop :=
allTypes (fun T => edgeSets T (fun e => allAt T (fun s => allLists T (fun states =>
  implies (Cover T e s states) (implies (Cap T e s)
    (iffP (Cycle T e s) (someAt T (fun y => run T e s y (lengthOf T states)))))))))

theorem cycle_law : CycleLaw := by
  intro T e s
  exact PriceOfHonesty.paidReturn_iff_cycle

theorem pump_law : PumpLaw := by
  intro T e s
  exact PriceOfHonesty.unbounded_of_return

theorem exact_law : ExactLaw := by
  intro T e s states cover cap
  have cov : PriceOfHonesty.Covers e s states := fun {x} h => cover x h
  have bound : PriceOfHonesty.Cap e s 1 := fun {x w y} h e0 => cap x w y h e0
  exact PriceOfHonesty.exact_threshold cov bound

end PaidCycle
