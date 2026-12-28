import Four
noncomputable section
open CollisionRing WindowBridge WindowBridge.RoomA WindowBridge.RoomA.Budget

namespace FourQuestions

def iffP (a b : Prop) := a ↔ b
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def negP (a : Prop) := ¬a
abbrev Scalar := ℝ
abbrev ErrorFn := V → Scalar
def allR (f : Scalar → Prop) := ∀ x, f x
def allE (f : ErrorFn → Prop) := ∀ e, f e
def someE (f : ErrorFn → Prop) := ∃ e, f e
def leR (a b : Scalar) := a ≤ b
def equalR (a b : Scalar) := a = b
def absR (x : Scalar) := |x|
def atTarget (u : ErrorFn) := u nextPoint
def fits := Selected0.consistent
def aReply := Selected1.u
def bReply := Selected0.u
def cReply := Selected2.u
def dReply := Selected3.u
def tolerance : Scalar := 3/100
def low : Scalar := -83/3600
def high : Scalar := 11/360

def Close : ErrorFn → Prop :=
fun u => leR (absR (atTarget u)) tolerance

def FourLaw : Prop :=
both (both (Close aReply) (negP (fits aReply)))
 (both (both (Close bReply) (fits bReply))
  (both (both (negP (Close cReply)) (fits cReply))
        (both (negP (Close dReply)) (negP (fits dReply)))))

def SplitLaw : Prop :=
both (someE (fun u => both (fits u) (Close u)))
     (someE (fun u => both (fits u) (negP (Close u))))

def SignedLaw : Prop :=
allR (fun y => iffP (someE (fun u => both (fits u) (equalR (atTarget u) y)))
                   (both (leR low y) (leR y high)))

def PriceLaw : Prop :=
allR (fun d => iffP (allE (fun u => implies (fits u) (leR (absR (atTarget u)) d)))
                   (leR high d))

theorem four_law : FourLaw := by
  exact ⟨⟨Selected1.target,Selected1.evidence⟩,⟨Selected0.target,Selected0.evidence⟩,
    ⟨Selected2.target,Selected2.evidence⟩,⟨Selected3.target,Selected3.evidence⟩⟩

theorem split_law : SplitLaw := by
  obtain ⟨a,u,ok,bad⟩ := Recipient.distinct_answers
  exact ⟨a, u, ok, not_le.mpr bad⟩

theorem signed_law : SignedLaw := by
  exact Recipient.possible

theorem price_law : PriceLaw := by
  intro d
  unfold iffP allE implies fits leR absR atTarget high
  constructor
  · intro f
    have c := f Selected2.u Selected2.evidence
    rw [Recipient.at_requirement.2.2.1,abs_of_pos (by norm_num)] at c
    exact c
  · intro paid u ok
    have y := (Recipient.possible (u nextPoint)).mp ⟨u,ok,rfl⟩
    exact abs_le.mpr ⟨by linarith,by linarith⟩

end FourQuestions
