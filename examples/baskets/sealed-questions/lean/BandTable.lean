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
noncomputable section
namespace BandTable
open ClockAlgebra ClockRank Crossings FourSigns ImageForm ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents BowForm Cap
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192




def Windows (q d : Q) :=
  Box q d 9 312700748 312700770 ∧
  Box q d 11 755279169 755279190 ∧
  Box q d 13 1197832730 1197832750 ∧
  Box q d 15 1640361350 1640361370

theorem anchors_law :
  Guide originX 1 21083729 21083750 21083731 1054187 ∧
  Guide originX 3 202294270 202294290 202294281 10114714 ∧
  Guide originX 5 383465770 383465790 383465779 19173289 ∧
  Guide originX 7 564598230 564598250 564598236 28229912 ∧
  Guide originX 9 745691650 745691670 745691667 37284583 ∧
  Guide originX 11 926746070 926746090 926746086 46337304 ∧
  Guide originX 13 1107761490 1107761510 1107761505 55388075 ∧
  Guide originX 15 1288737930 1288737950 1288737939 64436897 ∧
  Guide originX 17 1469675390 1469675410 1469675401 73483770 ∧
  Guide originX 19 1650573890 1650573910 1650573905 82528695 ∧
  Guide originX 21 1831433450 1831433470 1831433464 91571673 := by
  norm_num [Guide,probe,swing,originX,base,val,qa,qb,qc,mkQ,Crossings.cast]

theorem bounds_law (q d : Q) (h : Legal d) (win : Windows q d) :
  Band q d 1 21083729 21083750 ∧
  Band q d 3 202294270 202294290 ∧
  Band q d 5 383465770 383465790 ∧
  Band q d 7 564598230 564598250 ∧
  Band q d 9 745691650 745691670 ∧
  Band q d 11 926746070 926746090 ∧
  Band q d 13 1107761490 1107761510 ∧
  Band q d 15 1288737930 1288737950 ∧
  Band q d 17 1469675390 1469675410 ∧
  Band q d 19 1650573890 1650573910 ∧
  Band q d 21 1831433450 1831433470 := by
  obtain ⟨⟨a,b⟩,⟨c,e⟩,⟨f,g⟩,⟨i,j⟩⟩ := win
  have x : 0<qa d := by simpa [val] using h 0 le_rfl (by norm_num)
  have y := h 1 (by norm_num) le_rfl
  unfold probe swing at a b c e f g i j
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  all_goals
    unfold guide bow
    unfold val at *
    linarith only [a,b,c,e,f,g,i,j,x,y]

theorem pass_law (n : Nat) (h : 8 ≤ n) (p q d : Q) (ok : Allowed p q d)
    (win : Windows q d) (w : K) (legal : XWall w) (read : Agrees n originX p d w) : Mark p q d w := by
  obtain ⟨l1,l3,l5,l7,l9,l11,l13,l15,l17,l19,l21⟩ := anchors_law
  obtain ⟨u1,u3,u5,u7,u9,u11,u13,u15,u17,u19,u21⟩ := bounds_law q d ok.1 win
  rcases legal with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact transfer_law n h p q d ok _ _ _ _ _ l1 u1 read
  · exact transfer_law n h p q d ok _ _ _ _ _ l3 u3 read
  · exact transfer_law n h p q d ok _ _ _ _ _ l5 u5 read
  · exact transfer_law n h p q d ok _ _ _ _ _ l7 u7 read
  · exact transfer_law n h p q d ok _ _ _ _ _ l9 u9 read
  · exact transfer_law n h p q d ok _ _ _ _ _ l11 u11 read
  · exact transfer_law n h p q d ok _ _ _ _ _ l13 u13 read
  · exact transfer_law n h p q d ok _ _ _ _ _ l15 u15 read
  · exact transfer_law n h p q d ok _ _ _ _ _ l17 u17 read
  · exact transfer_law n h p q d ok _ _ _ _ _ l19 u19 read
  · exact transfer_law n h p q d ok _ _ _ _ _ l21 u21 read
end BandTable
