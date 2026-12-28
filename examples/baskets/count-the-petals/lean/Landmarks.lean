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
noncomputable section
namespace Landmarks
open ClockAlgebra ClockRank Crossings ImageForm FourSigns ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents BowForm Cap BandTable SwapY FourRivals TileChoice AllFour FineWindows OneAway Survival ExactCell FarSide
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192




theorem east1_law (p d : Q) (h : 0 < qa d) (box : Frame d)
    (h0 : Cell p d 1 10541865509)
    (h1 : Cell p d 5 191732889530)
    (h2 : Cell p d 21 915716732076) :
    East p d := by
  obtain ⟨l0,r0⟩ := h0
  obtain ⟨l1,r1⟩ := h1
  obtain ⟨l2,r2⟩ := h2
  obtain ⟨_,b,c,u,v⟩ := box
  unfold East
  unfold swing leftEnd rightEnd val at *
  refine ⟨?_,?_,?_⟩ <;> linarith only [l0,r0,l1,r1,l2,r2,h,b,c,u,v]

theorem east2_law (p d : Q) (h : 0 < qa d) (box : Frame d)
    (h0 : Cell p d 1 10541865509)
    (h1 : Cell p d 3 101147140894)
    (h2 : Cell p d 21 915716732076) :
    East p d := by
  obtain ⟨l0,r0⟩ := h0
  obtain ⟨l1,r1⟩ := h1
  obtain ⟨l2,r2⟩ := h2
  obtain ⟨_,b,c,u,v⟩ := box
  unfold East
  unfold swing leftEnd rightEnd val at *
  refine ⟨?_,?_,?_⟩ <;> linarith only [l0,r0,l1,r1,l2,r2,h,b,c,u,v]

theorem east3_law (p d : Q) (h : 0 < qa d) (box : Frame d)
    (h0 : Cell p d 3 101147140894)
    (h1 : Cell p d 5 191732889530)
    (h2 : Cell p d 21 915716732076) :
    East p d := by
  obtain ⟨l0,r0⟩ := h0
  obtain ⟨l1,r1⟩ := h1
  obtain ⟨l2,r2⟩ := h2
  obtain ⟨_,b,c,u,v⟩ := box
  unfold East
  unfold swing leftEnd rightEnd val at *
  refine ⟨?_,?_,?_⟩ <;> linarith only [l0,r0,l1,r1,l2,r2,h,b,c,u,v]

theorem east4_law (p d : Q) (h : 0 < qa d) (box : Frame d)
    (h0 : Cell p d 1 10541865509)
    (h1 : Cell p d 15 644368969685)
    (h2 : Cell p d 19 825286952576) :
    East p d := by
  obtain ⟨l0,r0⟩ := h0
  obtain ⟨l1,r1⟩ := h1
  obtain ⟨l2,r2⟩ := h2
  obtain ⟨_,b,c,u,v⟩ := box
  unfold East
  unfold swing leftEnd rightEnd val at *
  refine ⟨?_,?_,?_⟩ <;> linarith only [l0,r0,l1,r1,l2,r2,h,b,c,u,v]

theorem east5_law (p d : Q) (h : 0 < qa d) (box : Frame d)
    (h0 : Cell p d 1 10541865509)
    (h1 : Cell p d 7 282299118225)
    (h2 : Cell p d 21 915716732076) :
    East p d := by
  obtain ⟨l0,r0⟩ := h0
  obtain ⟨l1,r1⟩ := h1
  obtain ⟨l2,r2⟩ := h2
  obtain ⟨_,b,c,u,v⟩ := box
  unfold East
  unfold swing leftEnd rightEnd val at *
  refine ⟨?_,?_,?_⟩ <;> linarith only [l0,r0,l1,r1,l2,r2,h,b,c,u,v]

theorem east6_law (p d : Q) (h : 0 < qa d) (box : Frame d)
    (h0 : Cell p d 1 10541865509)
    (h1 : Cell p d 5 191732889530)
    (h2 : Cell p d 9 372845833787) :
    East p d := by
  obtain ⟨l0,r0⟩ := h0
  obtain ⟨l1,r1⟩ := h1
  obtain ⟨l2,r2⟩ := h2
  obtain ⟨_,b,c,u,v⟩ := box
  unfold East
  unfold swing leftEnd rightEnd val at *
  refine ⟨?_,?_,?_⟩ <;> linarith only [l0,r0,l1,r1,l2,r2,h,b,c,u,v]

theorem east7_law (p d : Q) (h : 0 < qa d) (box : Frame d)
    (h0 : Cell p d 3 101147140894)
    (h1 : Cell p d 5 191732889530)
    (h2 : Cell p d 15 644368969685) :
    East p d := by
  obtain ⟨l0,r0⟩ := h0
  obtain ⟨l1,r1⟩ := h1
  obtain ⟨l2,r2⟩ := h2
  obtain ⟨_,b,c,u,v⟩ := box
  unfold East
  unfold swing leftEnd rightEnd val at *
  refine ⟨?_,?_,?_⟩ <;> linarith only [l0,r0,l1,r1,l2,r2,h,b,c,u,v]

theorem east8_law (p d : Q) (h : 0 < qa d) (box : Frame d)
    (h0 : Cell p d 3 101147140894)
    (h1 : Cell p d 7 282299118225)
    (h2 : Cell p d 13 553880752719) :
    East p d := by
  obtain ⟨l0,r0⟩ := h0
  obtain ⟨l1,r1⟩ := h1
  obtain ⟨l2,r2⟩ := h2
  obtain ⟨_,b,c,u,v⟩ := box
  unfold East
  unfold swing leftEnd rightEnd val at *
  refine ⟨?_,?_,?_⟩ <;> linarith only [l0,r0,l1,r1,l2,r2,h,b,c,u,v]

theorem east9_law (p d : Q) (h : 0 < qa d) (box : Frame d)
    (h0 : Cell p d 1 10541865509)
    (h1 : Cell p d 9 372845833787)
    (h2 : Cell p d 13 553880752719) :
    East p d := by
  obtain ⟨l0,r0⟩ := h0
  obtain ⟨l1,r1⟩ := h1
  obtain ⟨l2,r2⟩ := h2
  obtain ⟨_,b,c,u,v⟩ := box
  unfold East
  unfold swing leftEnd rightEnd val at *
  refine ⟨?_,?_,?_⟩ <;> linarith only [l0,r0,l1,r1,l2,r2,h,b,c,u,v]

theorem north1_law (q d : Q) (h : 0 < qa d) (box : Frame d)
    (h0 : Cell q d 11 377639585578)
    (h1 : Cell q d 13 598916371742)
    (h2 : Cell q d 15 820180683318) :
    North q d := by
  obtain ⟨l0,r0⟩ := h0
  obtain ⟨l1,r1⟩ := h1
  obtain ⟨l2,r2⟩ := h2
  obtain ⟨_,b,c,u,v⟩ := box
  unfold North
  unfold swing leftEnd rightEnd val at *
  refine ⟨?_,?_,?_⟩ <;> linarith only [l0,r0,l1,r1,l2,r2,h,b,c,u,v]

theorem north2_law (q d : Q) (h : 0 < qa d) (box : Frame d)
    (h0 : Cell q d 9 156350375109)
    (h1 : Cell q d 13 598916371742)
    (h2 : Cell q d 15 820180683318) :
    North q d := by
  obtain ⟨l0,r0⟩ := h0
  obtain ⟨l1,r1⟩ := h1
  obtain ⟨l2,r2⟩ := h2
  obtain ⟨_,b,c,u,v⟩ := box
  unfold North
  unfold swing leftEnd rightEnd val at *
  refine ⟨?_,?_,?_⟩ <;> linarith only [l0,r0,l1,r1,l2,r2,h,b,c,u,v]

theorem north3_law (q d : Q) (h : 0 < qa d) (box : Frame d)
    (h0 : Cell q d 9 156350375109)
    (h1 : Cell q d 11 377639585578)
    (h2 : Cell q d 15 820180683318) :
    North q d := by
  obtain ⟨l0,r0⟩ := h0
  obtain ⟨l1,r1⟩ := h1
  obtain ⟨l2,r2⟩ := h2
  obtain ⟨_,b,c,u,v⟩ := box
  unfold North
  unfold swing leftEnd rightEnd val at *
  refine ⟨?_,?_,?_⟩ <;> linarith only [l0,r0,l1,r1,l2,r2,h,b,c,u,v]

theorem north4_law (q d : Q) (h : 0 < qa d) (box : Frame d)
    (h0 : Cell q d 9 156350375109)
    (h1 : Cell q d 11 377639585578)
    (h2 : Cell q d 13 598916371742) :
    North q d := by
  obtain ⟨l0,r0⟩ := h0
  obtain ⟨l1,r1⟩ := h1
  obtain ⟨l2,r2⟩ := h2
  obtain ⟨_,b,c,u,v⟩ := box
  unfold North
  unfold swing leftEnd rightEnd val at *
  refine ⟨?_,?_,?_⟩ <;> linarith only [l0,r0,l1,r1,l2,r2,h,b,c,u,v]
end Landmarks
