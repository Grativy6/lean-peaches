import ReturningWitness

namespace CycleCredit

def iffP (a b : Prop) := a ↔ b
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def either (a b : Prop) := a ∨ b
def negP (a : Prop) := ¬a
def allTypes (f : Type → Prop) := ∀ T : Type, f T
def allAt (T : Type) (f : T → Prop) := ∀ x, f x
def someAt (T : Type) (f : T → Prop) := ∃ x, f x
def sameAt (T : Type) (x y : T) := x = y
def allLists (T : Type) (f : List T → Prop) := ∀ xs, f xs
def inList (T : Type) (x : T) (xs : List T) := x ∈ xs
def family (T : Type) (f : (T → Prop) → Prop) := ∀ q, f q
def anyFamily (T : Type) (f : (T → Prop) → Prop) := ∃ q, f q
def allEdges (T : Type) (f : (T → T → Prop) → Prop) := ∀ e, f e
def credit (T : Type) := @ReturningWitness.Has T

def Walk : ∀ T : Type, (T → T → Prop) → T → T → Prop :=
fun T e x y => credit T e (fun z => sameAt T z x) y

def Cycle : ∀ T : Type, (T → T → Prop) → T → Prop :=
fun T e x => someAt T (fun y => both (e y x) (Walk T e x y))

def FitsDesk : ∀ T : Type, (T → T → Prop) → (T → Prop) → (T → Prop) → Prop :=
fun T e seed q => allAt T (fun x => iffP (q x)
  (either (seed x) (someAt T (fun y => both (e y x) (q y)))))

def RootLaw : Prop :=
allTypes (fun T => allEdges T (fun e => family T (fun s =>
  FitsDesk T e s (credit T e s))))

def TraceLaw : Prop :=
allTypes (fun T => allEdges T (fun e => family T (fun s => allAt T (fun x =>
  iffP (credit T e s x) (someAt T (fun y => both (s y) (Walk T e y x)))))))

def ForcedLaw : Prop :=
allTypes (fun T => allEdges T (fun e => family T (fun s => allAt T (fun x =>
  iffP (family T (fun q => implies (FitsDesk T e s q) (q x))) (credit T e s x)))))

def PhantomLaw : Prop :=
allTypes (fun T => allEdges T (fun e => family T (fun s => allAt T (fun x =>
  allLists T (fun desks => implies (allAt T (fun z => inList T z desks))
    (iffP (both (anyFamily T (fun q => both (FitsDesk T e s q) (q x))) (negP (credit T e s x)))
          (both (someAt T (fun a => both (Cycle T e a) (Walk T e a x))) (negP (credit T e s x)))))))))

theorem root_law : RootLaw := by
  intro T e s
  exact ReturningWitness.grounded_local

theorem trace_law : TraceLaw := by
  intro T e s x
  exact ReturningWitness.trace_iff

theorem forced_law : ForcedLaw := by
  intro T e s x
  exact ReturningWitness.forced_iff

theorem phantom_law : PhantomLaw := by
  intro T e s x desks cover
  exact ReturningWitness.phantom_iff desks cover

end CycleCredit
