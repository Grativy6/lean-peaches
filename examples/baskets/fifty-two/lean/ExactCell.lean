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
noncomputable section
namespace ExactCell
open ClockAlgebra ClockRank Crossings ImageForm FourSigns ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents BowForm Cap BandTable SwapY FourRivals TileChoice AllFour FineWindows OneAway Survival
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192


def leftEnd (m : K) :=
  (2*m-1)/2000000000000

def rightEnd (m : K) :=
  (2*m+1)/2000000000000

def Across (p d : Q) (w m : K) :=
  swing 10 p d w (leftEnd m) < 0 ∧ 0 < swing 10 p d w (rightEnd m)
def Cell (p d : Q) (w m : K) :=
  swing 10 p d w (leftEnd m) ≤ 0 ∧ 0 ≤ swing 10 p d w (rightEnd m)
def Source (p : Q) (w m : K) :=
  (∃ i : Int, m = Crossings.cast i) ∧ 0 ≤ leftEnd m ∧ leftEnd m < rightEnd m ∧
  rightEnd m ≤ 1 ∧ Across p base w m

theorem read_law (x p d : Q) (rise : Rising x base) (leg : Legal d) (inc : Rising p d)
    (w m : K) (z : Source x w m) (c : Agrees 12 x p d w) : Cell p d w m := by
  obtain ⟨⟨j,rfl⟩,lo,ab,hi,l,r⟩ := z
  obtain ⟨a,b,ha,⟨u,v,y⟩,i,p1,p2⟩ := c
  obtain ⟨q,t⟩ := bound_law x base base_law rise _ _ _ _ ha lo ab l hi r
  have left := (Crossings.separate_law i (j-1) _ _ p1 p2).2
  have right := (Crossings.separate_law i j _ _ p1 p2).1
  have h : leftEnd (Crossings.cast j) ≤ b ∧ b ≤ rightEnd (Crossings.cast j) := by
    unfold leftEnd at q ⊢
    unfold rightEnd at t ⊢
    unfold Crossings.cast at *
    push_cast at *
    have x1 := left (by linarith)
    have x2 := right (by linarith)
    constructor <;> linarith
  constructor
  · rcases h.1.eq_or_lt with e|e
    · rw [e,y]
    exact ((travel_law p d leg inc w _ _ lo e v).2 y).le
  · rcases h.2.eq_or_lt with e|e
    · rw [←e,y]
    exact ((travel_law p d leg inc w _ _ u e hi).1 y).le

theorem mimic_law (x p d : Q) (w m : K) (z : Source x w m)
    (c : Across p d w m) : Agrees 12 x p d w := by
  obtain ⟨⟨j,rfl⟩,lo,ab,hi,l,r⟩ := z
  obtain ⟨a,f,i,k⟩ := TimeBoxes.visit_law x base w _ _ lo ab hi l r
  obtain ⟨b,g,s,t⟩ := TimeBoxes.visit_law p d w _ _ lo ab hi c.1 c.2
  refine ⟨a,b,f,g,j,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> unfold leftEnd rightEnd at * <;> linarith

theorem sourceX1_law : Source originX 1 10541865509 := by
  refine ⟨⟨10541865509,by norm_num [Crossings.cast]⟩,?_⟩
  norm_num [Across,leftEnd,rightEnd,swing,originX,base,val,mkQ,qa,qb,qc]

theorem sourceX2_law : Source originX 3 101147140894 := by
  refine ⟨⟨101147140894,by norm_num [Crossings.cast]⟩,?_⟩
  norm_num [Across,leftEnd,rightEnd,swing,originX,base,val,mkQ,qa,qb,qc]

theorem sourceX3_law : Source originX 5 191732889530 := by
  refine ⟨⟨191732889530,by norm_num [Crossings.cast]⟩,?_⟩
  norm_num [Across,leftEnd,rightEnd,swing,originX,base,val,mkQ,qa,qb,qc]

theorem sourceX4_law : Source originX 7 282299118225 := by
  refine ⟨⟨282299118225,by norm_num [Crossings.cast]⟩,?_⟩
  norm_num [Across,leftEnd,rightEnd,swing,originX,base,val,mkQ,qa,qb,qc]

theorem sourceX5_law : Source originX 9 372845833787 := by
  refine ⟨⟨372845833787,by norm_num [Crossings.cast]⟩,?_⟩
  norm_num [Across,leftEnd,rightEnd,swing,originX,base,val,mkQ,qa,qb,qc]

theorem sourceX6_law : Source originX 11 463373043019 := by
  refine ⟨⟨463373043019,by norm_num [Crossings.cast]⟩,?_⟩
  norm_num [Across,leftEnd,rightEnd,swing,originX,base,val,mkQ,qa,qb,qc]

theorem sourceX7_law : Source originX 13 553880752719 := by
  refine ⟨⟨553880752719,by norm_num [Crossings.cast]⟩,?_⟩
  norm_num [Across,leftEnd,rightEnd,swing,originX,base,val,mkQ,qa,qb,qc]

theorem sourceX8_law : Source originX 15 644368969685 := by
  refine ⟨⟨644368969685,by norm_num [Crossings.cast]⟩,?_⟩
  norm_num [Across,leftEnd,rightEnd,swing,originX,base,val,mkQ,qa,qb,qc]

theorem sourceX9_law : Source originX 17 734837700707 := by
  refine ⟨⟨734837700707,by norm_num [Crossings.cast]⟩,?_⟩
  norm_num [Across,leftEnd,rightEnd,swing,originX,base,val,mkQ,qa,qb,qc]

theorem sourceX10_law : Source originX 19 825286952576 := by
  refine ⟨⟨825286952576,by norm_num [Crossings.cast]⟩,?_⟩
  norm_num [Across,leftEnd,rightEnd,swing,originX,base,val,mkQ,qa,qb,qc]

theorem sourceX11_law : Source originX 21 915716732076 := by
  refine ⟨⟨915716732076,by norm_num [Crossings.cast]⟩,?_⟩
  norm_num [Across,leftEnd,rightEnd,swing,originX,base,val,mkQ,qa,qb,qc]

theorem sourceY1_law : Source originY 9 156350375109 := by
  refine ⟨⟨156350375109,by norm_num [Crossings.cast]⟩,?_⟩
  norm_num [Across,leftEnd,rightEnd,swing,originY,base,val,mkQ,qa,qb,qc]

theorem sourceY2_law : Source originY 11 377639585578 := by
  refine ⟨⟨377639585578,by norm_num [Crossings.cast]⟩,?_⟩
  norm_num [Across,leftEnd,rightEnd,swing,originY,base,val,mkQ,qa,qb,qc]

theorem sourceY3_law : Source originY 13 598916371742 := by
  refine ⟨⟨598916371742,by norm_num [Crossings.cast]⟩,?_⟩
  norm_num [Across,leftEnd,rightEnd,swing,originY,base,val,mkQ,qa,qb,qc]

theorem sourceY4_law : Source originY 15 820180683318 := by
  refine ⟨⟨820180683318,by norm_num [Crossings.cast]⟩,?_⟩
  norm_num [Across,leftEnd,rightEnd,swing,originY,base,val,mkQ,qa,qb,qc]
end ExactCell
