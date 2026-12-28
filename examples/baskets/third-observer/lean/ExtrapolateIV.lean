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
namespace ExtrapolateIV
open ClockAlgebra ClockRank Crossings ImageForm FourSigns ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents BowForm Cap BandTable SwapY FourRivals TileChoice AllFour FineWindows OneAway Survival ExactCell FarSide
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192




theorem box40_law (p d : Q) (h : 0 < qa d)
    (h0 : Cell p d 3 101147140894)
    (h1 : Cell p d 5 191732889530)
    (h2 : Cell p d 9 372845833787)
    (h3 : Cell p d 15 644368969685)
    (h4 : Cell p d 19 825286952576) :
    Frame d := by
  obtain ⟨l0,r0⟩ := h0
  obtain ⟨l1,r1⟩ := h1
  obtain ⟨l2,r2⟩ := h2
  obtain ⟨l3,r3⟩ := h3
  obtain ⟨l4,r4⟩ := h4
  unfold Frame
  unfold swing leftEnd rightEnd val at *
  refine ⟨?_,?_,?_,?_,?_⟩
  · linarith only [h,r0,l1,r2,l3,r4]
  · linarith only [h,r0,l1,r2,l3,r4]
  · linarith only [h,l0,r1,l2,r3,l4]
  · linarith only [h,l0,r1,l2,r3,l4]
  · linarith only [h,r0,l1,r2,l3,r4]

theorem box41_law (p d : Q) (h : 0 < qa d)
    (h0 : Cell p d 3 101147140894)
    (h1 : Cell p d 5 191732889530)
    (h2 : Cell p d 9 372845833787)
    (h3 : Cell p d 15 644368969685)
    (h4 : Cell p d 21 915716732076) :
    Frame d := by
  obtain ⟨l0,r0⟩ := h0
  obtain ⟨l1,r1⟩ := h1
  obtain ⟨l2,r2⟩ := h2
  obtain ⟨l3,r3⟩ := h3
  obtain ⟨l4,r4⟩ := h4
  unfold Frame
  unfold swing leftEnd rightEnd val at *
  refine ⟨?_,?_,?_,?_,?_⟩
  · linarith only [h,r0,l1,r2,l3,r4]
  · linarith only [h,r0,l1,r2,l3,r4]
  · linarith only [h,l0,r1,l2,r3,l4]
  · linarith only [h,l0,r1,l2,r3,l4]
  · linarith only [h,r0,l1,r2,l3,r4]

theorem box42_law (p d : Q) (h : 0 < qa d)
    (h0 : Cell p d 3 101147140894)
    (h1 : Cell p d 5 191732889530)
    (h2 : Cell p d 9 372845833787)
    (h3 : Cell p d 17 734837700707)
    (h4 : Cell p d 21 915716732076) :
    Frame d := by
  obtain ⟨l0,r0⟩ := h0
  obtain ⟨l1,r1⟩ := h1
  obtain ⟨l2,r2⟩ := h2
  obtain ⟨l3,r3⟩ := h3
  obtain ⟨l4,r4⟩ := h4
  unfold Frame
  unfold swing leftEnd rightEnd val at *
  refine ⟨?_,?_,?_,?_,?_⟩
  · linarith only [h,r0,l1,r2,l3,r4]
  · linarith only [h,r0,l1,r2,l3,r4]
  · linarith only [h,l0,r1,l2,r3,l4]
  · linarith only [h,l0,r1,l2,r3,l4]
  · linarith only [h,r0,l1,r2,l3,r4]

theorem box43_law (p d : Q) (h : 0 < qa d)
    (h0 : Cell p d 3 101147140894)
    (h1 : Cell p d 5 191732889530)
    (h2 : Cell p d 9 372845833787)
    (h3 : Cell p d 19 825286952576)
    (h4 : Cell p d 21 915716732076) :
    Frame d := by
  obtain ⟨l0,r0⟩ := h0
  obtain ⟨l1,r1⟩ := h1
  obtain ⟨l2,r2⟩ := h2
  obtain ⟨l3,r3⟩ := h3
  obtain ⟨l4,r4⟩ := h4
  unfold Frame
  unfold swing leftEnd rightEnd val at *
  refine ⟨?_,?_,?_,?_,?_⟩
  · linarith only [h,r0,l1,r2,l3,r4]
  · linarith only [h,r0,l1,r2,l3,r4]
  · linarith only [h,l0,r1,l2,r3,l4]
  · linarith only [h,l0,r1,l2,r3,l4]
  · linarith only [h,r0,l1,r2,l3,r4]

theorem box44_law (p d : Q) (h : 0 < qa d)
    (h0 : Cell p d 3 101147140894)
    (h1 : Cell p d 5 191732889530)
    (h2 : Cell p d 11 463373043019)
    (h3 : Cell p d 15 644368969685)
    (h4 : Cell p d 21 915716732076) :
    Frame d := by
  obtain ⟨l0,r0⟩ := h0
  obtain ⟨l1,r1⟩ := h1
  obtain ⟨l2,r2⟩ := h2
  obtain ⟨l3,r3⟩ := h3
  obtain ⟨l4,r4⟩ := h4
  unfold Frame
  unfold swing leftEnd rightEnd val at *
  refine ⟨?_,?_,?_,?_,?_⟩
  · linarith only [h,r0,l1,r2,l3,r4]
  · linarith only [h,r0,l1,r2,l3,r4]
  · linarith only [h,l0,r1,l2,r3,l4]
  · linarith only [h,l0,r1,l2,r3,l4]
  · linarith only [h,r0,l1,r2,l3,r4]

theorem box45_law (p d : Q) (h : 0 < qa d)
    (h0 : Cell p d 3 101147140894)
    (h1 : Cell p d 5 191732889530)
    (h2 : Cell p d 11 463373043019)
    (h3 : Cell p d 17 734837700707)
    (h4 : Cell p d 21 915716732076) :
    Frame d := by
  obtain ⟨l0,r0⟩ := h0
  obtain ⟨l1,r1⟩ := h1
  obtain ⟨l2,r2⟩ := h2
  obtain ⟨l3,r3⟩ := h3
  obtain ⟨l4,r4⟩ := h4
  unfold Frame
  unfold swing leftEnd rightEnd val at *
  refine ⟨?_,?_,?_,?_,?_⟩
  · linarith only [h,r0,l1,r2,l3,r4]
  · linarith only [h,r0,l1,r2,l3,r4]
  · linarith only [h,l0,r1,l2,r3,l4]
  · linarith only [h,l0,r1,l2,r3,l4]
  · linarith only [h,r0,l1,r2,l3,r4]

theorem box46_law (p d : Q) (h : 0 < qa d)
    (h0 : Cell p d 3 101147140894)
    (h1 : Cell p d 5 191732889530)
    (h2 : Cell p d 11 463373043019)
    (h3 : Cell p d 19 825286952576)
    (h4 : Cell p d 21 915716732076) :
    Frame d := by
  obtain ⟨l0,r0⟩ := h0
  obtain ⟨l1,r1⟩ := h1
  obtain ⟨l2,r2⟩ := h2
  obtain ⟨l3,r3⟩ := h3
  obtain ⟨l4,r4⟩ := h4
  unfold Frame
  unfold swing leftEnd rightEnd val at *
  refine ⟨?_,?_,?_,?_,?_⟩
  · linarith only [h,r0,l1,r2,l3,r4]
  · linarith only [h,r0,l1,r2,l3,r4]
  · linarith only [h,l0,r1,l2,r3,l4]
  · linarith only [h,l0,r1,l2,r3,l4]
  · linarith only [h,r0,l1,r2,l3,r4]

theorem box47_law (p d : Q) (h : 0 < qa d)
    (h0 : Cell p d 3 101147140894)
    (h1 : Cell p d 5 191732889530)
    (h2 : Cell p d 13 553880752719)
    (h3 : Cell p d 15 644368969685)
    (h4 : Cell p d 19 825286952576) :
    Frame d := by
  obtain ⟨l0,r0⟩ := h0
  obtain ⟨l1,r1⟩ := h1
  obtain ⟨l2,r2⟩ := h2
  obtain ⟨l3,r3⟩ := h3
  obtain ⟨l4,r4⟩ := h4
  unfold Frame
  unfold swing leftEnd rightEnd val at *
  refine ⟨?_,?_,?_,?_,?_⟩
  · linarith only [h,r0,l1,r2,l3,r4]
  · linarith only [h,r0,l1,r2,l3,r4]
  · linarith only [h,l0,r1,l2,r3,l4]
  · linarith only [h,l0,r1,l2,r3,l4]
  · linarith only [h,r0,l1,r2,l3,r4]

theorem box48_law (p d : Q) (h : 0 < qa d)
    (h0 : Cell p d 3 101147140894)
    (h1 : Cell p d 5 191732889530)
    (h2 : Cell p d 13 553880752719)
    (h3 : Cell p d 15 644368969685)
    (h4 : Cell p d 21 915716732076) :
    Frame d := by
  obtain ⟨l0,r0⟩ := h0
  obtain ⟨l1,r1⟩ := h1
  obtain ⟨l2,r2⟩ := h2
  obtain ⟨l3,r3⟩ := h3
  obtain ⟨l4,r4⟩ := h4
  unfold Frame
  unfold swing leftEnd rightEnd val at *
  refine ⟨?_,?_,?_,?_,?_⟩
  · linarith only [h,r0,l1,r2,l3,r4]
  · linarith only [h,r0,l1,r2,l3,r4]
  · linarith only [h,l0,r1,l2,r3,l4]
  · linarith only [h,l0,r1,l2,r3,l4]
  · linarith only [h,r0,l1,r2,l3,r4]

theorem box49_law (p d : Q) (h : 0 < qa d)
    (h0 : Cell p d 3 101147140894)
    (h1 : Cell p d 5 191732889530)
    (h2 : Cell p d 13 553880752719)
    (h3 : Cell p d 17 734837700707)
    (h4 : Cell p d 21 915716732076) :
    Frame d := by
  obtain ⟨l0,r0⟩ := h0
  obtain ⟨l1,r1⟩ := h1
  obtain ⟨l2,r2⟩ := h2
  obtain ⟨l3,r3⟩ := h3
  obtain ⟨l4,r4⟩ := h4
  unfold Frame
  unfold swing leftEnd rightEnd val at *
  refine ⟨?_,?_,?_,?_,?_⟩
  · linarith only [h,r0,l1,r2,l3,r4]
  · linarith only [h,r0,l1,r2,l3,r4]
  · linarith only [h,l0,r1,l2,r3,l4]
  · linarith only [h,l0,r1,l2,r3,l4]
  · linarith only [h,r0,l1,r2,l3,r4]

theorem box50_law (p d : Q) (h : 0 < qa d)
    (h0 : Cell p d 3 101147140894)
    (h1 : Cell p d 5 191732889530)
    (h2 : Cell p d 13 553880752719)
    (h3 : Cell p d 19 825286952576)
    (h4 : Cell p d 21 915716732076) :
    Frame d := by
  obtain ⟨l0,r0⟩ := h0
  obtain ⟨l1,r1⟩ := h1
  obtain ⟨l2,r2⟩ := h2
  obtain ⟨l3,r3⟩ := h3
  obtain ⟨l4,r4⟩ := h4
  unfold Frame
  unfold swing leftEnd rightEnd val at *
  refine ⟨?_,?_,?_,?_,?_⟩
  · linarith only [h,r0,l1,r2,l3,r4]
  · linarith only [h,r0,l1,r2,l3,r4]
  · linarith only [h,l0,r1,l2,r3,l4]
  · linarith only [h,l0,r1,l2,r3,l4]
  · linarith only [h,r0,l1,r2,l3,r4]

theorem box51_law (p d : Q) (h : 0 < qa d)
    (h0 : Cell p d 3 101147140894)
    (h1 : Cell p d 7 282299118225)
    (h2 : Cell p d 13 553880752719)
    (h3 : Cell p d 15 644368969685)
    (h4 : Cell p d 21 915716732076) :
    Frame d := by
  obtain ⟨l0,r0⟩ := h0
  obtain ⟨l1,r1⟩ := h1
  obtain ⟨l2,r2⟩ := h2
  obtain ⟨l3,r3⟩ := h3
  obtain ⟨l4,r4⟩ := h4
  unfold Frame
  unfold swing leftEnd rightEnd val at *
  refine ⟨?_,?_,?_,?_,?_⟩
  · linarith only [h,r0,l1,r2,l3,r4]
  · linarith only [h,r0,l1,r2,l3,r4]
  · linarith only [h,l0,r1,l2,r3,l4]
  · linarith only [h,l0,r1,l2,r3,l4]
  · linarith only [h,r0,l1,r2,l3,r4]

theorem box52_law (p d : Q) (h : 0 < qa d)
    (h0 : Cell p d 3 101147140894)
    (h1 : Cell p d 7 282299118225)
    (h2 : Cell p d 13 553880752719)
    (h3 : Cell p d 19 825286952576)
    (h4 : Cell p d 21 915716732076) :
    Frame d := by
  obtain ⟨l0,r0⟩ := h0
  obtain ⟨l1,r1⟩ := h1
  obtain ⟨l2,r2⟩ := h2
  obtain ⟨l3,r3⟩ := h3
  obtain ⟨l4,r4⟩ := h4
  unfold Frame
  unfold swing leftEnd rightEnd val at *
  refine ⟨?_,?_,?_,?_,?_⟩
  · linarith only [h,r0,l1,r2,l3,r4]
  · linarith only [h,r0,l1,r2,l3,r4]
  · linarith only [h,l0,r1,l2,r3,l4]
  · linarith only [h,l0,r1,l2,r3,l4]
  · linarith only [h,r0,l1,r2,l3,r4]
end ExtrapolateIV
