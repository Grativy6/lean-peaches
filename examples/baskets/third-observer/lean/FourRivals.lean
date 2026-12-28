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
import SwapY
noncomputable section
namespace FourRivals
open ClockAlgebra ClockRank Crossings FourSigns ImageForm ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents SwapY
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192




theorem cells_law (n : Nat) (g : 8≤n) (h : n≤11) :
    Cell n 1054186551 ∧
    Cell n 10114714089 ∧
    Cell n 19173288953 ∧
    Cell n 28229911823 ∧
    Cell n 37284583379 ∧
    Cell n 46337304302 ∧
    Cell n 55388075272 ∧
    Cell n 64436896968 ∧
    Cell n 73483770071 ∧
    Cell n 82528695258 ∧
    Cell n 91571673208 ∧
    Cell n 15635037511 ∧
    Cell n 37763958558 ∧
    Cell n 59891637174 ∧
    Cell n 82018068332 := by
  have z : n=8 ∨ n=9 ∨ n=10 ∨ n=11 := by omega
  rcases z with rfl|rfl|rfl|rfl
  · exact ⟨⟨1054187,by decide⟩,⟨10114714,by decide⟩,⟨19173289,by decide⟩,⟨28229912,by decide⟩,⟨37284583,by decide⟩,⟨46337304,by decide⟩,⟨55388075,by decide⟩,⟨64436897,by decide⟩,⟨73483770,by decide⟩,⟨82528695,by decide⟩,⟨91571673,by decide⟩,⟨15635038,by decide⟩,⟨37763959,by decide⟩,⟨59891637,by decide⟩,⟨82018068,by decide⟩⟩
  · exact ⟨⟨10541866,by decide⟩,⟨101147141,by decide⟩,⟨191732890,by decide⟩,⟨282299118,by decide⟩,⟨372845834,by decide⟩,⟨463373043,by decide⟩,⟨553880753,by decide⟩,⟨644368970,by decide⟩,⟨734837701,by decide⟩,⟨825286953,by decide⟩,⟨915716732,by decide⟩,⟨156350375,by decide⟩,⟨377639586,by decide⟩,⟨598916372,by decide⟩,⟨820180683,by decide⟩⟩
  · exact ⟨⟨105418655,by decide⟩,⟨1011471409,by decide⟩,⟨1917328895,by decide⟩,⟨2822991182,by decide⟩,⟨3728458338,by decide⟩,⟨4633730430,by decide⟩,⟨5538807527,by decide⟩,⟨6443689697,by decide⟩,⟨7348377007,by decide⟩,⟨8252869526,by decide⟩,⟨9157167321,by decide⟩,⟨1563503751,by decide⟩,⟨3776395856,by decide⟩,⟨5989163717,by decide⟩,⟨8201806833,by decide⟩⟩
  · exact ⟨⟨1054186551,by decide⟩,⟨10114714089,by decide⟩,⟨19173288953,by decide⟩,⟨28229911823,by decide⟩,⟨37284583379,by decide⟩,⟨46337304302,by decide⟩,⟨55388075272,by decide⟩,⟨64436896968,by decide⟩,⟨73483770071,by decide⟩,⟨82528695258,by decide⟩,⟨91571673208,by decide⟩,⟨15635037511,by decide⟩,⟨37763958558,by decide⟩,⟨59891637174,by decide⟩,⟨82018068332,by decide⟩⟩

theorem altXWindows_law :
    Window originX altX 1 1054186551 ∧
    Window originX altX 3 10114714089 ∧
    Window originX altX 5 19173288953 ∧
    Window originX altX 7 28229911823 ∧
    Window originX altX 9 37284583379 ∧
    Window originX altX 11 46337304302 ∧
    Window originX altX 13 55388075272 ∧
    Window originX altX 15 64436896968 ∧
    Window originX altX 17 73483770071 ∧
    Window originX altX 19 82528695258 ∧
    Window originX altX 21 91571673208 := by
  norm_num [Window,swing,originX,base,altX,altD,val,qa,qb,qc,mkQ,Crossings.cast]

theorem altXMatches_law (n : Nat) (g : 8≤n) (h : n≤11) :
    ∀ w : K, XWall w → Agrees n originX altX altD w := by
  obtain ⟨x1,x3,x5,x7,x9,x11,x13,x15,x17,x19,x21,_,_,_,_⟩ := cells_law n g h
  obtain ⟨l1,l3,l5,l7,l9,l11,l13,l15,l17,l19,l21⟩ := altXWindows_law
  intro w z
  rcases z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact SwapY.lower_law n _ _ _ _ x1 l1
  · exact SwapY.lower_law n _ _ _ _ x3 l3
  · exact SwapY.lower_law n _ _ _ _ x5 l5
  · exact SwapY.lower_law n _ _ _ _ x7 l7
  · exact SwapY.lower_law n _ _ _ _ x9 l9
  · exact SwapY.lower_law n _ _ _ _ x11 l11
  · exact SwapY.lower_law n _ _ _ _ x13 l13
  · exact SwapY.lower_law n _ _ _ _ x15 l15
  · exact SwapY.lower_law n _ _ _ _ x17 l17
  · exact SwapY.lower_law n _ _ _ _ x19 l19
  · exact SwapY.lower_law n _ _ _ _ x21 l21

theorem omit9Windows_law :
    Window originY omit9 11 37763958558 ∧
    Window originY omit9 13 59891637174 ∧
    Window originY omit9 15 82018068332 := by
  norm_num [Window,swing,originY,base,omit9,altD,val,qa,qb,qc,mkQ,Crossings.cast]

theorem omit9Matches_law (n : Nat) (g : 8≤n) (h : n≤11) :
    Agrees n originY omit9 altD 11 ∧
    Agrees n originY omit9 altD 13 ∧
    Agrees n originY omit9 altD 15 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,y11,y13,y15⟩ := cells_law n g h
  obtain ⟨l11,l13,l15⟩ := omit9Windows_law
  exact ⟨SwapY.lower_law n _ _ _ _ y11 l11,SwapY.lower_law n _ _ _ _ y13 l13,SwapY.lower_law n _ _ _ _ y15 l15⟩

theorem omit11Windows_law :
    Window originY omit11 9 15635037511 ∧
    Window originY omit11 13 59891637174 ∧
    Window originY omit11 15 82018068332 := by
  norm_num [Window,swing,originY,base,omit11,altD,val,qa,qb,qc,mkQ,Crossings.cast]

theorem omit11Matches_law (n : Nat) (g : 8≤n) (h : n≤11) :
    Agrees n originY omit11 altD 9 ∧
    Agrees n originY omit11 altD 13 ∧
    Agrees n originY omit11 altD 15 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,y9,_,y13,y15⟩ := cells_law n g h
  obtain ⟨l9,l13,l15⟩ := omit11Windows_law
  exact ⟨SwapY.lower_law n _ _ _ _ y9 l9,SwapY.lower_law n _ _ _ _ y13 l13,SwapY.lower_law n _ _ _ _ y15 l15⟩

theorem omit13Windows_law :
    Window originY omit13 9 15635037511 ∧
    Window originY omit13 11 37763958558 ∧
    Window originY omit13 15 82018068332 := by
  norm_num [Window,swing,originY,base,omit13,altD,val,qa,qb,qc,mkQ,Crossings.cast]

theorem omit13Matches_law (n : Nat) (g : 8≤n) (h : n≤11) :
    Agrees n originY omit13 altD 9 ∧
    Agrees n originY omit13 altD 11 ∧
    Agrees n originY omit13 altD 15 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,y9,y11,_,y15⟩ := cells_law n g h
  obtain ⟨l9,l11,l15⟩ := omit13Windows_law
  exact ⟨SwapY.lower_law n _ _ _ _ y9 l9,SwapY.lower_law n _ _ _ _ y11 l11,SwapY.lower_law n _ _ _ _ y15 l15⟩

theorem omit15Windows_law :
    Window originY omit15 9 15635037511 ∧
    Window originY omit15 11 37763958558 ∧
    Window originY omit15 13 59891637174 := by
  norm_num [Window,swing,originY,base,omit15,altD,val,qa,qb,qc,mkQ,Crossings.cast]

theorem omit15Matches_law (n : Nat) (g : 8≤n) (h : n≤11) :
    Agrees n originY omit15 altD 9 ∧
    Agrees n originY omit15 altD 11 ∧
    Agrees n originY omit15 altD 13 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,y9,y11,y13,_⟩ := cells_law n g h
  obtain ⟨l9,l11,l13⟩ := omit15Windows_law
  exact ⟨SwapY.lower_law n _ _ _ _ y9 l9,SwapY.lower_law n _ _ _ _ y11 l11,SwapY.lower_law n _ _ _ _ y13 l13⟩
end FourRivals
