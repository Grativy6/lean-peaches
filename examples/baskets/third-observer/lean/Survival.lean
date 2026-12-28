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
import TileChoice
import SwapY
import FourRivals
import AllFour
import FineWindows
import OneAway
noncomputable section
namespace Survival
open ClockAlgebra ClockRank Crossings FourSigns ImageForm ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents BowForm Cap BandTable TileChoice SwapY FourRivals AllFour FineWindows OneAway
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192




def FiveX (w : K) := w=1 ∨ w=5 ∨ w=9 ∨ w=15 ∨ w=21
def FourY (w : K) := w=9 ∨ w=11 ∨ w=13 ∨ w=15
def cut (X : K → Prop) (v w : K) := X w ∧ w≠v
def Safe (n : Nat) (X Y : K → Prop) :=
  (∀ v, Decides n (cut X v) Y) ∧ (∀ v, Decides n X (cut Y v))

theorem losesX_law (v : K) : Three (cut FiveX v) := by
  have w (i : K) (l : XWall i) (f : FiveX i) (g : i≠v) : Use (cut FiveX v) i := ⟨l,f,g⟩
  have a : 1≠v → Use (cut FiveX v) 1 := w _ (by simp [XWall]) (by simp [FiveX])
  have b : 5≠v → Use (cut FiveX v) 5 := w _ (by simp [XWall]) (by simp [FiveX])
  have c : 9≠v → Use (cut FiveX v) 9 := w _ (by simp [XWall]) (by simp [FiveX])
  have d : 15≠v → Use (cut FiveX v) 15 := w _ (by simp [XWall]) (by simp [FiveX])
  by_cases j : 1=v
  · exact ⟨_,_,_,b (by linarith),c (by linarith),d (by linarith),by norm_num,by norm_num⟩
  by_cases k : 5=v
  · exact ⟨_,_,_,a j,c (by linarith),d (by linarith),by norm_num,by norm_num⟩
  by_cases t : 9=v
  · exact ⟨_,_,_,a j,b k,d (by linarith),by norm_num,by norm_num⟩
  exact ⟨_,_,_,a j,b k,c t,by norm_num,by norm_num⟩

theorem losesY_law (n : Nat) (g : 12≤n) (v : K) : Decides n FiveX (cut FourY v) := by
  intro p q d ok xs ys
  obtain ⟨a,b,c,e,f,k,l,m,u⟩ := FineWindows.bounds_law
  have x := bin_law n g originX p d parent_law.2.1 ok.1 ok.2.1
  have y := bin_law n g originY q d parent_law.2.2 ok.1 ok.2.2
  have s0 := x _ _ _ _ _ a (xs 1 ⟨by simp [XWall],by simp [FiveX]⟩)
  have s1 := x _ _ _ _ _ b (xs 5 ⟨by simp [XWall],by simp [FiveX]⟩)
  have s2 := x _ _ _ _ _ c (xs 9 ⟨by simp [XWall],by simp [FiveX]⟩)
  have s3 := x _ _ _ _ _ e (xs 15 ⟨by simp [XWall],by simp [FiveX]⟩)
  have s4 := x _ _ _ _ _ f (xs 21 ⟨by simp [XWall],by simp [FiveX]⟩)
  obtain ⟨r,s,t,z⟩ := ys
  have s5 (h : 9≠v) := y _ _ _ _ _ k (r ⟨by simp [FourY],h⟩)
  have s6 (h : 11≠v) := y _ _ _ _ _ l (s ⟨by simp [FourY],h⟩)
  have s7 (h : 13≠v) := y _ _ _ _ _ m (t ⟨by simp [FourY],h⟩)
  have s8 (h : 15≠v) := y _ _ _ _ _ u (z ⟨by simp [FourY],h⟩)
  by_cases i : 9=v
  · exact loss1_law p q d ok s0 s1 s2 s3 s4 (s6 (by linarith)) (s7 (by linarith)) (s8 (by linarith))
  by_cases j : 11=v
  · exact loss2_law p q d ok s0 s1 s2 s3 s4 (s5 i) (s7 (by linarith)) (s8 (by linarith))
  by_cases o : 13=v
  · exact loss3_law p q d ok s0 s1 s2 s3 s4 (s5 i) (s6 j) (s8 (by linarith))
  exact loss4_law p q d ok s0 s1 s2 s3 s4 (s5 i) (s6 j) (s7 o)

theorem price_law (n : Nat) (X Y : K → Prop) (ok : Safe n X Y) : 12≤n := by
  by_contra! h
  have z := (vertical_law n (by omega) _ _ (ok.2 9)).1
  exact z.2 rfl

theorem nine_law (n : Nat) : Safe n FiveX FourY ↔ 12≤n := by
  constructor
  · exact price_law n _ _
  intro g
  refine ⟨fun v => enough_law n (by omega) _ _ (losesX_law v) ?_,losesY_law n g⟩
  simp [EveryY,FourY]

theorem any_law (n : Nat) : (∃ X Y, Safe n X Y) ↔ 12≤n := by
  constructor
  · rintro ⟨X,Y,h⟩
    exact price_law n X Y h
  exact fun h => ⟨FiveX,FourY,(nine_law n).mpr h⟩
end Survival
