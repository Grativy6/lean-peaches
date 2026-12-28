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
import PickEvents
import BowForm
import Cap
import BandTable
noncomputable section
namespace TileChoice
open ClockAlgebra ClockRank Crossings FourSigns ImageForm ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents BowForm Cap BandTable
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192




def Use (X : K → Prop) (w : K) := XWall w ∧ X w

def Three (X : K → Prop) :=
  ∃ a b c : K, Use X a ∧ Use X b ∧ Use X c ∧ a+2≤b ∧ b+2≤c

def EveryY (Y : K → Prop) := Y 9 ∧ Y 11 ∧ Y 13 ∧ Y 15

def RecordX (n : Nat) (X : K → Prop) (p d : Q) :=
  ∀ a : K, Use X a → Agrees n originX p d a
def RecordY (n : Nat) (Y : K → Prop) (q d : Q) :=
  (Y 9 → Agrees n originY q d 9) ∧ (Y 11 → Agrees n originY q d 11) ∧
  (Y 13 → Agrees n originY q d 13) ∧ (Y 15 → Agrees n originY q d 15)
def Decides (n : Nat) (X Y : K → Prop) :=
  ∀ p q d : Q, Allowed p q d → RecordX n X p d → RecordY n Y q d → Hyper p q d

theorem enough_law (n : Nat) (g : 8≤n) (X Y : K → Prop)
    (tr : Three X) (all : EveryY Y) : Decides n X Y := by
  intro p q d ok rx ry
  obtain ⟨a,b,c,k,l,m,u,v⟩ := tr
  obtain ⟨_,_,_,_,z4,z5,z6,z7⟩ := guides_law
  obtain ⟨h,i,j,o⟩ := all
  obtain ⟨f,g1,g2,g3⟩ := ry
  have r := box_law _ g _ _ _ parent_law.2.2 ok.1 ok.2.2 _ _ _ _ _ z4 (f h)
  have s := box_law _ g _ _ _ parent_law.2.2 ok.1 ok.2.2 _ _ _ _ _ z5 (g1 i)
  have t := box_law _ g _ _ _ parent_law.2.2 ok.1 ok.2.2 _ _ _ _ _ z6 (g2 j)
  have z := box_law _ g _ _ _ parent_law.2.2 ok.1 ok.2.2 _ _ _ _ _ z7 (g3 o)
  have test (w : K) (h' : Use X w) := pass_law _ g _ _ _ ok ⟨r,s,t,z⟩ w h'.1 (rx _ h')
  have e := Cap.shape_law _ _ _ ok a b c u v (test a k) (test b l) (test c m)
  have x : 0<qa d := by simpa [val] using ok.1 0 le_rfl (by norm_num)
  have ar := FourY.positive_law d x (FourY.squeeze_law q d r.1 s.2 t.1 z.2)
  refine ⟨drawing_law _ _ _ ok.1 e,?_⟩
  rw [outline_law]
  exact mul_pos (mul_self_pos.mpr e) ar

theorem gap_law (a b : K) (e : XWall a) (f : XWall b) (h : a<b) : a+2≤b := by
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases f with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num at *

def Beyond (X : K → Prop) :=
  ∀ a b : K, XWall a → XWall b → a<b → ∃ c : K, Use X c ∧ c≠a ∧ c≠b

theorem sorted_law (X : K → Prop) (h : Beyond X) : Three X := by
  have order (a b : K) (u : Use X a) (v : Use X b) (lt : a<b) : Three X := by
    obtain ⟨c,x,y,z⟩ := h a b u.1 v.1 lt
    have gap := gap_law a b u.1 v.1 lt
    rcases lt_or_gt_of_ne y with ca|ac
    · exact ⟨c,a,b,x,u,v,gap_law _ _ x.1 u.1 ca,gap⟩
    rcases lt_or_gt_of_ne z with cb|bc
    · exact ⟨a,c,b,u,x,v,gap_law _ _ u.1 x.1 ac,gap_law _ _ x.1 v.1 cb⟩
    exact ⟨a,b,c,u,v,x,gap,gap_law _ _ v.1 x.1 bc⟩
  obtain ⟨a,u,j,_⟩ := h 1 3 (Or.inl rfl) (Or.inr (Or.inl rfl)) (by norm_num)
  have l : (1:K)<a := by
    have w := u.1
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (j rfl).elim | norm_num
  obtain ⟨b,v,_,k⟩ := h 1 a (Or.inl rfl) u.1 l
  rcases lt_or_gt_of_ne k with ba|ab
  · exact order b a v u ba
  exact order a b u v ab
end TileChoice
