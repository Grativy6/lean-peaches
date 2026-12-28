import FourSigns
import ImageForm
import ConicClock
import WallTimes
import TimeBoxes
import ClockFaces
import ThreeKnots
import FourY
import ThreeX
import Secants
import Parabola
import FewValues
noncomputable section
namespace PickEvents
open ClockAlgebra ClockRank Crossings FourSigns ImageForm ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192




def XWall (w : K) := w=1 ∨ w=3 ∨ w=5 ∨ w=7 ∨ w=9 ∨ w=11 ∨ w=13 ∨ w=15 ∨ w=17 ∨ w=19 ∨ w=21
def YWall (w : K) := w=9 ∨ w=11 ∨ w=13 ∨ w=15

def Retain (n m : Nat) (x : Nat → K) (u p d : Q) :=
  ∀ i, i<m → Agrees n u p d (wave 10 u base (x i))
def Menu (m r : Nat) (x y : Nat → K) :=
  Times m x ∧ Times r y ∧ (∀ i, i<m → XWall (wave 10 originX base (x i))) ∧
  (∀ i, i<r → YWall (wave 10 originY base (y i)))
def Wins (n m r : Nat) (x y : Nat → K) :=
  ∀ p q d : Q, Allowed p q d → Retain n m x originX p d → Retain n r y originY q d → Hyper p q d

def Possible (n limit : Nat) :=
  ∃ (m r : Nat) (x y : Nat → K), m+r ≤ limit ∧ Menu m r x y ∧ Wins n m r x y

theorem from_all_law (n : Nat) (m r : Nat) (x y : Nat → K) (menu : Menu m r x y)
    (p q d : Q) (all : AllEvents n p q d) : Retain n m x originX p d ∧ Retain n r y originY q d := by
  obtain ⟨_,_,xw,yw⟩ := menu
  obtain ⟨⟨a,b,c,e,f,g,h,j⟩,i,k,l,s,t,u,v⟩ := all
  constructor
  · intro z hz
    rcases xw z hz with h0|h0|h0|h0|h0|h0|h0|h0|h0|h0|h0 <;> rw [h0] <;> assumption
  · intro z hz
    rcases yw z hz with h0|h0|h0|h0 <;> rw [h0] <;> assumption

theorem exact_law (n m : Nat) (x : Nat → K) (u p d : Q) (leg : Legal d)
    (h : Times m x) (f : Same m x u p d) : Retain n m x u p d := by
  intro i hi
  let t := x i
  let v := (10:K)^n*t+1/2
  obtain ⟨lo,up⟩ := h.1 i hi
  have s : Seen ⌊v⌋ (2*10^n*t) := by
    have a := Int.floor_le v
    have b := Int.lt_floor_add_one v
    unfold Seen Crossings.cast
    dsimp [v] at *
    constructor <;> linarith
  refine ⟨t,t,⟨lo,up,?_⟩,⟨lo,up,?_⟩,⌊v⌋,s,s⟩
  · exact (sign_law 10 u base _ _ base_law lo up).2.2.mpr rfl
  · apply (sign_law 10 p d _ _ leg lo up).2.2.mpr
    unfold wave
    rw [f i hi]

theorem cost_law (n limit : Nat) (ok : Possible n limit) : 8≤n ∧ 7≤limit := by
  obtain ⟨m,r,x,y,num,menu,earn⟩ := ok
  have a : Forces n AllEvents := by
    intro p q d leg h
    obtain ⟨i,j⟩ := from_all_law n m r x y menu p q d h
    exact earn _ _ _ leg i j
  have b : DeterminesShape m r x y := by
    intro p q d allow left right
    exact earn _ _ _ allow (PickEvents.exact_law n _ _ _ _ _ allow.1 menu.1 left)
      (PickEvents.exact_law n _ _ _ _ _ allow.1 menu.2.1 right)
  exact ⟨(minimal_law n).2.mp a,le_trans (necessary_law _ _ _ _ menu.1 menu.2.1 b) num⟩

theorem instant_law (n : Nat) (u p d : Q) (w : K) (z : Agrees n u p d w) :
    ∃ a : K, 0≤a ∧ a≤1 ∧ wave 10 u base a=w := by
  obtain ⟨a,_,⟨lo,hi,eq⟩,_⟩ := z
  exact ⟨a,lo,hi,(sign_law _ _ _ _ _ base_law lo hi).2.2.mp eq⟩

theorem order_law (p : Q) (h : Rising p base) (a b : K) (lo : 0≤b) (hi : a≤1)
    (f : wave 10 p base a<wave 10 p base b) : a<b := by
  rcases lt_trichotomy a b with k|k|k
  · exact k
  · subst b;linarith
  have q := FewValues.ordered_law p h b a lo k hi
  unfold wave at f;linarith
end PickEvents
