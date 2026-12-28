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
noncomputable section
namespace SevenChanges
open ClockAlgebra ClockRank Crossings FourSigns ImageForm ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192




def slots (a b c d : K) : Nat → K
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

theorem layout_law :
    ∃ x y : Nat → K, Menu 3 4 x y ∧
      wave 10 originX base (x 0)=1 ∧ wave 10 originX base (x 1)=9 ∧ wave 10 originX base (x 2)=21 ∧
      wave 10 originY base (y 0)=9 ∧ wave 10 originY base (y 1)=11 ∧
      wave 10 originY base (y 2)=13 ∧ wave 10 originY base (y 3)=15 := by
  obtain ⟨h0,h1,h2,j0,j1,j2,j3⟩ := selection_law _ _ _ _ (complete_law 8)
  obtain ⟨a,al,ah,aw⟩ := instant_law _ _ _ _ _ h0
  obtain ⟨b,bl,bh,bw⟩ := instant_law _ _ _ _ _ h1
  obtain ⟨c,cl,ch,cw⟩ := instant_law _ _ _ _ _ h2
  obtain ⟨r,rl,rh,rw⟩ := instant_law _ _ _ _ _ j0
  obtain ⟨s,sl,sh,sw⟩ := instant_law _ _ _ _ _ j1
  obtain ⟨t,tl,th,tw⟩ := instant_law _ _ _ _ _ j2
  obtain ⟨u,ul,uh,uw⟩ := instant_law _ _ _ _ _ j3
  have ab := order_law _ parent_law.2.1 _ _ bl ah (by linarith)
  have bc := order_law _ parent_law.2.1 _ _ cl bh (by linarith)
  have rs := order_law _ parent_law.2.2 _ _ sl rh (by linarith)
  have st := order_law _ parent_law.2.2 _ _ tl sh (by linarith)
  have tu := order_law _ parent_law.2.2 _ _ ul th (by linarith)
  refine ⟨slots a b c c,slots r s t u,⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩,aw,bw,cw,rw,sw,tw,uw⟩
  · intro i hi
    rcases i with _|_|_|i <;> first | omega | (simp only [slots];constructor <;> assumption)
  · intro i j h k
    rcases i with _|_|_|i <;> rcases j with _|_|_|j <;> first | omega | (simp only [slots];linarith)
  · intro i hi
    rcases i with _|_|_|_|i <;> first | omega | (simp only [slots];constructor <;> assumption)
  · intro i j h k
    rcases i with _|_|_|_|i <;> rcases j with _|_|_|_|j <;> first | omega | (simp only [slots];linarith)
  · intro i hi
    rcases i with _|_|_|i <;> first | omega | (simp [slots,XWall,aw,bw,cw])
  · intro i hi
    rcases i with _|_|_|_|i <;> first | omega | (simp [slots,YWall,rw,sw,tw,uw])

theorem obtain_law (n limit : Nat) (hn : 8≤n) (hl : 7≤limit) : Possible n limit := by
  obtain ⟨x,y,r,a,b,c,e,f,g,h⟩ := layout_law
  refine ⟨3,4,x,y,by omega,r,?_⟩
  intro p q d ok hx hy
  apply ThreeX.image_law _ hn p q d ok
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [←a];exact hx 0 (by decide)
  · rw [←b];exact hx 1 (by decide)
  · rw [←c];exact hx 2 (by decide)
  · rw [←e];exact hy 0 (by decide)
  · rw [←f];exact hy 1 (by decide)
  · rw [←g];exact hy 2 (by decide)
  · rw [←h];exact hy 3 (by decide)

theorem minimum_law (n limit : Nat) : Possible n limit ↔ 8≤n ∧ 7≤limit :=
  ⟨cost_law n limit,fun h => obtain_law n limit h.1 h.2⟩
end SevenChanges
