import PaceEngine
noncomputable section
open Pattern Lever PaceEngine

namespace NineteenSteps

def leN (a b : Nat) := a ≤ b
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def allN (f : Nat → Prop) := ∀ i, f i
def zero := 0
abbrev Scalar := ℝ
def allR (p : Scalar → Prop) := ∀ x, p x
def someR (p : Scalar → Prop) := ∃ x, p x
def eqR (x y : Scalar) := x=y
def leR (x y : Scalar) := x≤y
def ltR (x y : Scalar) := x<y
def allW (p : Rates → Prop) := ∀ w, p w
def someW (p : Rates → Prop) := ∃ w, p w
def r1 : Scalar := 1
def r0 : Scalar := 0
def twice (x : Scalar) := 2*x
def complement (x : Scalar) := 1-x
def followsRule (x : Scalar) := Lever.Runs 16 x
def hit := PaceEngine.stops

def Input : Scalar → Prop :=
fun x => both (ltR r0 x) (leR (twice x) r1)

def Quiet : Rates → Nat → Scalar → Prop :=
fun w h q => allN (fun j => implies (leN h j) (eqR (w j zero) q))

def StartLaw : Prop :=
allR (fun x => implies (Input x) (someW (fun w => followsRule x w)))

def StopLaw : Prop :=
allR (fun x => implies (Input x) (allW (fun w => implies (followsRule x w)
  (both (hit w 19) (Quiet w 19 (complement (twice x)))))))

def FreedomLaw : Prop :=
allR (fun q => implies (leR r0 q) (implies (ltR q r1) (someR (fun x =>
  someW (fun w => both (Input x) (both (followsRule x w) (both (hit w 19) (Quiet w 19 q))))))))

def UniqueLaw : Prop :=
allR (fun x => allW (fun w => allW (fun v =>
 implies (followsRule x w) (implies (followsRule x v)
 (allN (fun j => allN (fun r => implies (leN r j)
   (eqR (w j r) (v j r)))))))))

theorem start_law : StartLaw := by
  intro x h
  exact (PaceEngine.nineteen h.1 h.2).1

theorem stop_law : StopLaw := by
  intro x h
  exact (PaceEngine.nineteen h.1 h.2).2

theorem freedom_law : FreedomLaw := by
  intro q l h
  obtain ⟨x,w,a,b,m,e⟩ := PaceEngine.freedom l h
  exact ⟨x,w,⟨a,b⟩,m,e⟩

theorem unique_law : UniqueLaw := by
  intro x w v p q
  exact LeverUnique.forced p q

end NineteenSteps
