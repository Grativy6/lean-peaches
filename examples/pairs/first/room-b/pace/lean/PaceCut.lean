import Nineteen

namespace PaceCut

def eqN (a b : Nat) := a = b
def neN (a b : Nat) := a ≠ b
def ltN (a b : Nat) := a < b
def leN (a b : Nat) := a ≤ b
def iffP (a b : Prop) := a ↔ b
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def negP (a : Prop) := ¬a
def allN (f : Nat → Prop) := ∀ i, f i
def someN (f : Nat → Prop) := ∃ i, f i
def timesN (a b : Nat) := a*b
def nextN (a : Nat) := a+1
def zero := 0
def two := 2

def Visible : Nat → Prop :=
fun h => allN (fun r => allN (fun f =>
  implies (ltN r h) (implies (ltN f h)
  (implies (ltN zero f) (implies (leN f r) (implies (ltN (nextN f) h)
    (neN (timesN f h) (timesN (nextN f) r))))))))

def Factor : Nat → Prop :=
fun h => someN (fun m => someN (fun d =>
  both (leN two m) (both (leN two d) (eqN h (timesN m d)))))

def First : Nat → Nat → Prop :=
fun t h => both (ltN t h) (both (Visible h)
  (allN (fun j => implies (ltN t j) (implies (Visible j) (leN h j)))))

def RepeatLaw : Prop :=
allN (fun h => iffP (negP (Visible h)) (Factor h))

def OrdinaryLaw : Prop :=
allN (fun h => iffP (Visible h) (negP (Factor h)))

def EighteenLaw : Prop :=
negP (Visible 18)

def NineteenLaw : Prop :=
Visible 19

def FirstLaw : Prop :=
First 17 19

def EmptyLaw : Prop :=
both (Visible zero) (both (Visible 1) (Visible two))

private theorem view (h : Nat) : Visible h ↔ Nineteen.visible h := by
  constructor
  · intro all r f
    exact all r.val f.val r.isLt f.isLt
  intro all r f hr hf
  exact all ⟨r,hr⟩ ⟨f,hf⟩

theorem repeat_law : RepeatLaw := by
  intro h
  unfold iffP negP
  rw [view]
  exact Nineteen.repeat_iff h

theorem ordinary_law : OrdinaryLaw := by
  intro h
  constructor
  · exact fun v f => (repeat_law h).mpr f v
  intro nf
  apply (view h).mpr
  apply Decidable.byContradiction
  intro n
  exact nf ((repeat_law h).mp (fun v => n ((view h).mp v)))

theorem eighteen_law : EighteenLaw := by
  intro v
  exact Nineteen.eighteen ((view 18).mp v)

theorem nineteen_law : NineteenLaw := by
  exact (view 19).mpr Nineteen.nineteen

theorem first_law : FirstLaw := by
  obtain ⟨later,ok,first⟩ := Nineteen.after_seventeen
  exact ⟨later,(view 19).mpr ok,fun j h v => first j h ((view j).mp v)⟩

theorem empty_law : EmptyLaw := by
  exact ⟨(view 0).mpr (by decide),(view 1).mpr (by decide),(view 2).mpr (by decide)⟩

end PaceCut
