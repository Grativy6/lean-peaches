import CollisionRing
noncomputable section
open CollisionRing
open scoped RealInnerProductSpace

namespace ContactPlane

def iffP (a b : Prop) := a ↔ b
def both (a b : Prop) := a ∧ b
def negP (a : Prop) := ¬a
abbrev Scalar := ℝ
def allVec (f : V → Prop) := ∀ v, f v
def x (v : V) : Scalar := v 0
def y (v : V) : Scalar := v 1
def z (v : V) : Scalar := v 2
def equal (a b : Scalar) := a = b
def plus (a b : Scalar) := a+b
def minus (a b : Scalar) := a-b
def square (a : Scalar) := a^2
def twice (a : Scalar) := 2*a
def four (a : Scalar) := 4*a
def r0 : Scalar := 0
def r1 : Scalar := 1
def r2 : Scalar := 2
def r4 : Scalar := 4
def r9 : Scalar := 9
def r13 : Scalar := 13
def r45 : Scalar := 45
def r81 : Scalar := 81
def chosen : V := blueOut
def alternative : V := other

def Momentum : V → V → Prop :=
fun a b => both (equal (twice (plus (x a) (x b))) r9)
  (both (equal (plus (y a) (y b)) r0) (equal (plus (z a) (z b)) r0))

def Magnitude : V → Scalar :=
fun v => plus (plus (square (x v)) (square (y v))) (square (z v))

def Normal : V → Scalar :=
fun v => plus (plus (twice (x v)) (twice (y v))) (z v)

def Energy : V → V → Prop :=
fun a b => equal (four (plus (Magnitude a) (Magnitude b))) r81

def Separate : V → V → Prop :=
fun a b => equal (minus (Normal b) (Normal a)) r9

def Circle : V → Prop :=
fun b => both (equal (Normal b) r9)
  (equal (plus (plus (square (minus (four (x b)) r13))
                     (square (minus (four (y b)) r4)))
               (square (minus (four (z b)) r2))) r45)

def Straight : V → Prop :=
fun b => both (equal (x b) (twice (z b))) (equal (y b) (twice (z b)))

def Blue : V → Prop :=
fun b => both (equal (x b) r2) (both (equal (y b) r2) (equal (z b) r1))

def ChecksLaw : Prop :=
allVec (fun a => allVec (fun b =>
  iffP (both (Momentum a b) (both (Energy a b) (Separate a b)))
       (both (Momentum a b) (Circle b))))

def StraightLaw : Prop :=
allVec (fun b => iffP (both (Circle b) (Straight b)) (Blue b))

def DifferentLaw : Prop :=
both (Circle chosen) (both (Circle alternative) (negP (Blue alternative)))

private theorem momentum_iff (a b : V) : Momentum a b ↔ a = incoming-b := by
  unfold Momentum both equal twice plus x y z r9 r0
  constructor
  · rintro ⟨u,v,w⟩
    ext i
    fin_cases i <;> norm_num [incoming] <;> linarith
  rintro rfl
  norm_num [incoming]

private theorem energy_iff (a b : V) : Energy a b ↔ kinetic a b=kinetic incoming 0 := by
  unfold Energy equal four Magnitude plus x y z square r81
  rw [kinetic, kinetic, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
     ← real_inner_self_eq_norm_sq,dot3,dot3,dot3]
  norm_num [incoming]
  constructor <;> intro h <;> linarith

private theorem sep_iff (a b : V) :
    Separate a b ↔ ⟪b-a,N⟫ = -⟪(0:V)-incoming,N⟫ := by
  unfold Separate Normal equal minus plus twice x y z r9
  rw [dot3,dot3]
  norm_num [incoming,N]
  constructor <;> intro h <;> linarith

private theorem circle_iff (b : V) : Circle b ↔ onCircle b := by
  unfold Circle Normal both equal plus twice four minus square r2 r4 r9 r13 r45 x y z
  rw [onCircle, ← sq_eq_sq₀ dist_nonneg Rpos.le, R_sq,dist_eq_norm,
      ← real_inner_self_eq_norm_sq,dot3,dot3]
  norm_num [C,N]
  constructor <;> rintro ⟨p,q⟩ <;> constructor <;> linarith

theorem checks_law : ChecksLaw := by
  intro a b
  unfold iffP both
  rw [energy_iff,sep_iff,circle_iff]
  have h := checks_iff a b
  unfold passes at h
  rw [← eq_sub_iff_add_eq] at h
  rwa [momentum_iff]

theorem straight_law : StraightLaw := by
  intro b
  have direction : Straight b ↔ normalOnly N b := by
    unfold Straight both equal x y z twice
    constructor
    · rintro ⟨u,v⟩
      refine ⟨3*b 2,?_⟩
      ext i
      fin_cases i <;> norm_num [N] <;> linarith
    rintro ⟨j,rfl⟩
    norm_num [N]
    ring
  have result : Blue b ↔ b=blueOut := by
    unfold Blue both equal r2 r1 x y z
    constructor
    · rintro ⟨a,c,d⟩
      ext i
      fin_cases i <;> norm_num [blueOut] <;> assumption
    rintro rfl
    norm_num [blueOut]
  unfold iffP both
  rw [circle_iff,direction,result]
  exact only_point b

theorem different_law : DifferentLaw := by
  norm_num [DifferentLaw,both,negP,chosen,alternative,Circle,Blue,Normal,
    plus,square,minus,equal,twice,four,r1,r2,r4,r9,r13,r45,x,y,z,blueOut,other]

end ContactPlane
