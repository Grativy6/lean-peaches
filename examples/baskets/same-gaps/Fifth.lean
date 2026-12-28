import Receipts

namespace SameGaps
open SunflowerGaps OneBend


set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
def first (a : Spot) (l : Field) := a::l
def Five : Field :=
first (pt 660 (-118)) (four (pt (-74) 850) (pt (-468) 598) (pt (-546) (-437)) (pt (-71) (-887)))

def Kiss : Field :=
four (pt (-236) (-150)) (pt (-336) (-208)) (pt (-145) (-160)) (pt 132 (-186))

def Square : Field :=
four (pt 0 0) (pt 5 0) (pt 5 5) (pt 0 5)

def FiveLaw : Prop :=
both (yes (Pass yesN Five)) (yes (Scan yesN noneN Five))

def LimitLaw : Prop :=
both (AllOf yesN Five) (deny (FitsAll yesN Five))

def CornerLaw : Prop :=
both (deny (FitsAll noneN Kiss)) (FitsAll yesN Kiss)

def SquareLaw : Prop :=
both (deny (FitsAll noneN Square)) (allN (fun w => imp (positive w) (FitsAll w Square)))

def SmallGapLaw : Prop :=
allN (fun k => iffP (Miss yesN k) (below (plus (plus two two) yesN) k))

theorem five_law : FiveLaw := by
  exact ⟨rfl,rfl⟩

theorem limit_law : LimitLaw := by
  refine ⟨(each_law _ _).mp five_law.1,?_⟩
  intro f
  have h : 5≤4 := two_arms_law _ _ five_law.2 f
  omega

theorem small_gap_law : SmallGapLaw := by
  intro k
  constructor
  · rintro ⟨xs,h,g,f⟩
    change lengthOf xs≤k at h
    change 5≤k
    by_cases e : lengthOf xs≤4
    · exact False.elim (f ((little_law _ _ e).mp g))
    omega
  · intro h
    exact ⟨Five,h,five_law.1,limit_law.2⟩

theorem corner_law : CornerLaw := by
  constructor
  · intro f
    have v : Pass noneN Kiss=true := (little_law _ _ (Nat.le_refl _) |>.mpr f)
    exact Bool.false_ne_true v
  · exact (little_law yesN Kiss (Nat.le_refl _)).mp rfl

theorem square_law : SquareLaw := by
  refine ⟨?_,?_⟩
  · intro f
    have v : Pass noneN Square=true := (little_law _ _ (Nat.le_refl _) |>.mpr f)
    exact Bool.false_ne_true v
  · intro w h
    exact flex_law w (0,0) (5,0) (5,5) (0,5) h ⟨rfl,rfl⟩

end SameGaps
