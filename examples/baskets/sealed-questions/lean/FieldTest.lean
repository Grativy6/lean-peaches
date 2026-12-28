import ImageForm
import FourSigns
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
import SwapY
import FourRivals
import TileChoice
import AllFour
import FineWindows
import OneAway
import Survival
import ExactCell
import FarSide
import Landmarks
import Layouts
noncomputable section
namespace FieldTest
open ClockAlgebra ClockRank Crossings ImageForm FourSigns ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents BowForm Cap BandTable SwapY FourRivals TileChoice AllFour FineWindows OneAway Survival ExactCell FarSide Landmarks Layouts
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192




def Pick (m : Nat) (w : K) :=
  (m.testBit 0 = true ∧ w=1) ∨
  (m.testBit 1 = true ∧ w=3) ∨
  (m.testBit 2 = true ∧ w=5) ∨
  (m.testBit 3 = true ∧ w=7) ∨
  (m.testBit 4 = true ∧ w=9) ∨
  (m.testBit 5 = true ∧ w=11) ∨
  (m.testBit 6 = true ∧ w=13) ∨
  (m.testBit 7 = true ∧ w=15) ∨
  (m.testBit 8 = true ∧ w=17) ∨
  (m.testBit 9 = true ∧ w=19) ∨
  (m.testBit 10 = true ∧ w=21)

def Wins (m : Nat) := Survival.Safe 12 (Pick m) Survival.FourY
def Rival (m : Nat) (p q d : Q) :=
  Allowed p q d ∧ Oval p q d ∧ RecordX 12 (Pick m) p d ∧
    RecordY 12 (cut Survival.FourY 15) q d
def Defeat (m : Nat) := ∃ p q d, Rival m p q d

theorem include_law {a b : Nat} (z : Layouts.subset a b = true) (w : K) (g : Pick a w) : Pick b w := by
  rcases g with ⟨u,rfl⟩|⟨u,rfl⟩|⟨u,rfl⟩|⟨u,rfl⟩|⟨u,rfl⟩|⟨u,rfl⟩|⟨u,rfl⟩|⟨u,rfl⟩|⟨u,rfl⟩|⟨u,rfl⟩|⟨u,rfl⟩
  · have h := bit_law _ _ 0 z u
    simp [Pick,h]
  · have h := bit_law _ _ 1 z u
    simp [Pick,h]
  · have h := bit_law _ _ 2 z u
    simp [Pick,h]
  · have h := bit_law _ _ 3 z u
    simp [Pick,h]
  · have h := bit_law _ _ 4 z u
    simp [Pick,h]
  · have h := bit_law _ _ 5 z u
    simp [Pick,h]
  · have h := bit_law _ _ 6 z u
    simp [Pick,h]
  · have h := bit_law _ _ 7 z u
    simp [Pick,h]
  · have h := bit_law _ _ 8 z u
    simp [Pick,h]
  · have h := bit_law _ _ 9 z u
    simp [Pick,h]
  · have h := bit_law _ _ 10 z u
    simp [Pick,h]

theorem union_law (a b : Nat) (w : K) (h : Pick (a ||| b) w) : Pick a w ∨ Pick b w := by
  rcases h with ⟨u,rfl⟩|⟨u,rfl⟩|⟨u,rfl⟩|⟨u,rfl⟩|⟨u,rfl⟩|⟨u,rfl⟩|⟨u,rfl⟩|⟨u,rfl⟩|⟨u,rfl⟩|⟨u,rfl⟩|⟨u,rfl⟩
  · rw [Nat.testBit_or] at u
    rcases Bool.or_eq_true_iff.mp u with g|g
    · left;simp [Pick,g]
    · right;simp [Pick,g]
  · rw [Nat.testBit_or] at u
    rcases Bool.or_eq_true_iff.mp u with g|g
    · left;simp [Pick,g]
    · right;simp [Pick,g]
  · rw [Nat.testBit_or] at u
    rcases Bool.or_eq_true_iff.mp u with g|g
    · left;simp [Pick,g]
    · right;simp [Pick,g]
  · rw [Nat.testBit_or] at u
    rcases Bool.or_eq_true_iff.mp u with g|g
    · left;simp [Pick,g]
    · right;simp [Pick,g]
  · rw [Nat.testBit_or] at u
    rcases Bool.or_eq_true_iff.mp u with g|g
    · left;simp [Pick,g]
    · right;simp [Pick,g]
  · rw [Nat.testBit_or] at u
    rcases Bool.or_eq_true_iff.mp u with g|g
    · left;simp [Pick,g]
    · right;simp [Pick,g]
  · rw [Nat.testBit_or] at u
    rcases Bool.or_eq_true_iff.mp u with g|g
    · left;simp [Pick,g]
    · right;simp [Pick,g]
  · rw [Nat.testBit_or] at u
    rcases Bool.or_eq_true_iff.mp u with g|g
    · left;simp [Pick,g]
    · right;simp [Pick,g]
  · rw [Nat.testBit_or] at u
    rcases Bool.or_eq_true_iff.mp u with g|g
    · left;simp [Pick,g]
    · right;simp [Pick,g]
  · rw [Nat.testBit_or] at u
    rcases Bool.or_eq_true_iff.mp u with g|g
    · left;simp [Pick,g]
    · right;simp [Pick,g]
  · rw [Nat.testBit_or] at u
    rcases Bool.or_eq_true_iff.mp u with g|g
    · left;simp [Pick,g]
    · right;simp [Pick,g]

theorem more_law {a b : Nat} (h : Layouts.subset a b=true) (ok : Wins a) : Wins b := by
  constructor
  · intro v p q d z f g
    apply ok.1 v p q d z _ g
    intro w u
    exact f w ⟨u.1,include_law h w u.2.1,u.2.2⟩
  intro v p q d z f g
  exact ok.2 v p q d z (fun w u => f w ⟨u.1,include_law h w u.2⟩) g

theorem less_law {a b : Nat} (h : Layouts.subset a b=true) {p q d : Q} (bad : Rival b p q d) :
    Rival a p q d :=
  ⟨bad.1,bad.2.1,fun w u => bad.2.2.1 w ⟨u.1,include_law h w u.2⟩,bad.2.2.2⟩

theorem veto_law (m : Nat) (bad : Defeat m) : ¬ Wins m := by
  obtain ⟨p,q,d,k,h,f,g⟩ := bad
  intro z
  exact lt_asymm (z.2 15 p q d k f g).2 h.2

theorem remove_law (X : K → Prop) (a b c d : K) (u : Use X a) (v : Use X b) (w : Use X c)
    (t : Use X d) (e : a+2≤b) (f : b+2≤c) (g : c+2≤d) (j : K) :
    TileChoice.Three (cut X j) := by
  have k (r : K) (h : Use X r) (z : r≠j) : Use (cut X j) r := ⟨h.1,h.2,z⟩
  by_cases h : a=j
  · exact ⟨b,c,d,k b v (by linarith),k c w (by linarith),k d t (by linarith),f,g⟩
  by_cases l : b=j
  · exact ⟨a,c,d,k a u h,k c w (by linarith),k d t (by linarith),by linarith,g⟩
  by_cases p : c=j
  · exact ⟨a,b,d,k a u h,k b v l,k d t (by linarith),e,by linarith⟩
  exact ⟨a,b,c,k a u h,k b v l,k c w p,e,f⟩

theorem readY_law (q d : Q) (leg : Legal d) (rise : Rising q d) (frame : Frame d)
    (v : K) (keep : RecordY 12 (cut Survival.FourY v) q d) : North q d := by
  have h : 0 < qa d := by simpa [val] using leg 0 le_rfl (by norm_num)
  obtain ⟨a,b,c,e⟩ := keep
  have y := ExactCell.read_law originY q d parent_law.2.2 leg rise
  have y1 (z : 9≠v) := y _ _ sourceY1_law (a ⟨by simp [Survival.FourY],z⟩)
  have y2 (z : 11≠v) := y _ _ sourceY2_law (b ⟨by simp [Survival.FourY],z⟩)
  have y3 (z : 13≠v) := y _ _ sourceY3_law (c ⟨by simp [Survival.FourY],z⟩)
  have y4 (z : 15≠v) := y _ _ sourceY4_law (e ⟨by simp [Survival.FourY],z⟩)
  by_cases l : 9=v
  · exact north1_law q d h frame (y2 (by linarith)) (y3 (by linarith)) (y4 (by linarith))
  by_cases r : 11=v
  · exact north2_law q d h frame (y1 l) (y3 (by linarith)) (y4 (by linarith))
  by_cases t : 13=v
  · exact north3_law q d h frame (y1 l) (y2 r) (y4 (by linarith))
  exact north4_law q d h frame (y1 l) (y2 r) (y3 t)

theorem ready_law (m : Nat) (a b c e : K)
    (A : Use (Pick m) a) (B : Use (Pick m) b) (C : Use (Pick m) c) (E : Use (Pick m) e)
    (x : a+2≤b) (y : b+2≤c) (z : c+2≤e)
    (cert : ∀ p d : Q, Legal d → Rising p d → RecordX 12 (Pick m) p d → Frame d ∧ East p d) :
    Wins m := by
  constructor
  · intro v
    apply enough_law _ (by decide) _ _ (remove_law _ a b c e A B C E x y z v)
    simp [EveryY,Survival.FourY]
  intro v p q d ok hx hy
  obtain ⟨t,r⟩ := cert p d ok.1 ok.2.1 hx
  exact verdict_law p q d ok t r (readY_law q d ok.1 ok.2.2 t v hy)

theorem select1_law (m : Nat) (b : m.testBit 0=true) : Use (Pick m) 1 := by
  simp [Use,XWall,Pick,b]

theorem select2_law (m : Nat) (b : m.testBit 1=true) : Use (Pick m) 3 := by
  simp [Use,XWall,Pick,b]

theorem select3_law (m : Nat) (b : m.testBit 2=true) : Use (Pick m) 5 := by
  simp [Use,XWall,Pick,b]

theorem select4_law (m : Nat) (b : m.testBit 3=true) : Use (Pick m) 7 := by
  simp [Use,XWall,Pick,b]

theorem select5_law (m : Nat) (b : m.testBit 4=true) : Use (Pick m) 9 := by
  simp [Use,XWall,Pick,b]

theorem select6_law (m : Nat) (b : m.testBit 5=true) : Use (Pick m) 11 := by
  simp [Use,XWall,Pick,b]

theorem select7_law (m : Nat) (b : m.testBit 6=true) : Use (Pick m) 13 := by
  simp [Use,XWall,Pick,b]

theorem select8_law (m : Nat) (b : m.testBit 7=true) : Use (Pick m) 15 := by
  simp [Use,XWall,Pick,b]

theorem select9_law (m : Nat) (b : m.testBit 8=true) : Use (Pick m) 17 := by
  simp [Use,XWall,Pick,b]

theorem select10_law (m : Nat) (b : m.testBit 9=true) : Use (Pick m) 19 := by
  simp [Use,XWall,Pick,b]

theorem select11_law (m : Nat) (b : m.testBit 10=true) : Use (Pick m) 21 := by
  simp [Use,XWall,Pick,b]
end FieldTest
