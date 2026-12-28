import Floor
noncomputable section
open Pattern Flow Settlement Reserve FollowUp Finset

namespace AfterTheVote

def leN (a b : Nat) := a ≤ b
def iffP (a b : Prop) := a ↔ b
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def allN (f : Nat → Prop) := ∀ i, f i
def someN (f : Nat → Prop) := ∃ i, f i
def nextN (a : Nat) := a+1
def zero := 0
abbrev Scalar := ℝ
def allR (f : Scalar → Prop) := ∀ x, f x
def allM (p : Clock → Prop) := ∀ m, p m
def allW (p : Rates → Prop) := ∀ w, p w
def someW (p : Rates → Prop) := ∃ w, p w
def eqR (x y : Scalar) := x = y
def leR (x y : Scalar) := x ≤ y
def positiveR (x : Scalar) := 0 < x
def subtract (x y : Scalar) := x-y
def plusR (x y : Scalar) := x+y
def quotient (x y : Scalar) := x/y
def productR (x y : Scalar) := x*y
def masks (n : Nat) : Scalar := 2^n
def countRF (r f : Nat) : Scalar := ways r f
def unitMass : Scalar := 1
def sumTo (n : Nat) (f : Nat → Scalar) := ∑ i ∈ range (n+1), f i
def table := Observable.Rule
def legal := Flow.Law
def past := Reserve.same
def heldMass := FollowUp.held
def cellMass := Pattern.cell

def Depart : Clock → Nat → Nat → Scalar :=
fun c n h => subtract unitMass (sumTo n (fun r => sumTo r (fun f => c h r f)))

def Always : Rates → Nat → Scalar → Prop :=
fun w n x => allW (fun v => implies (past w v n)
 (allN (fun h => implies (leN n h) (leR x (v h zero)))))

def Next : Rates → Nat → Scalar → Prop :=
fun w n y => someW (fun v => both (past w v n) (eqR (v (nextN n) zero) y))

def TableLaw : Prop :=
allM (fun c => implies (table c) (allN (fun n => allN (fun h =>
 implies (leN n h) (implies (positiveR (Depart c n h)) (allN (fun r =>
 implies (leN r n) (allN (fun f =>
  eqR (quotient (subtract (c n r f) (c h r f)) (Depart c n h))
      (quotient (countRF r f) (masks n)))))))))))

def BeforeLaw : Prop :=
allW (fun w => implies (legal w) (allN (fun n => allN (fun h =>
 implies (leN n h) (allN (fun r => implies (leN r n) (allN (fun f =>
  eqR (cellMass w n r f) (plusR (cellMass w h r f)
   (productR (subtract unitMass (heldMass w n h)) (quotient (countRF r f) (masks n))))))))))))

def QuietLaw : Prop :=
allW (fun w => implies (legal w) (allN (fun n => allR (fun x =>
 iffP (Always w n x) (someN (fun j => both (leN j n)
  (leR (plusR x (w n j)) (w n zero))))))))

def RangeLaw : Prop :=
allW (fun w => implies (legal w) (allN (fun n => allR (fun y =>
 iffP (Next w n y) (both (leR y (w n zero))
  (allN (fun j => implies (leN j n) (leR (subtract (w n zero) y) (w n j)))))))))

theorem table_law : TableLaw := by
  intro c p n h nh visible r rn f
  exact FollowUp.from_clocks p nh visible rn f

theorem before_law : BeforeLaw := by
  intro w ok n h nh r rn f
  exact FollowUp.disintegrate ok nh rn f

theorem quiet_law : QuietLaw := by
  intro w ok n x
  have a : Always w n x ↔ Floor.forcesAt w n 0 x := by
    simp only [Always, allW, allN, implies, past, leN, leR, zero, Floor.forcesAt, observe,
      Pattern.size, Nat.cast_one, one_mul]
  exact a.trans (Floor.receipt ok n x)

theorem range_law : RangeLaw := by
  intro w ok n y
  unfold iffP Next someW both past eqR nextN zero leR allN implies leN subtract
  constructor
  · rintro ⟨v, ext, eq⟩
    obtain ⟨c,⟨lo,hi⟩,take,_⟩ := Reserve.withdraw ext (Nat.le_succ n)
    rw [take 0 (Nat.zero_le _)] at eq
    constructor
    · linarith
    intro j l
    linarith [hi j l]
  · rintro ⟨l,u⟩
    have p : Reserve.available w n (w n 0-y) := ⟨sub_nonneg.mpr l, u⟩
    refine ⟨_,Reserve.once_law ok p,?_⟩
    simp [Reserve.once]

end AfterTheVote
