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
import FieldTest
import Winners
import EllipseTest
import Escapes
import EscapesII
import EscapesIII
import EscapesIV
import FiftyTwo
import HardCases
import ThirtyOne
noncomputable section
namespace ElevenLabels
open ClockAlgebra ClockRank Crossings ImageForm FourSigns ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents BowForm Cap BandTable SwapY FourRivals TileChoice AllFour FineWindows OneAway Survival ExactCell FarSide Landmarks Layouts FieldTest Winners EllipseTest Escapes EscapesII EscapesIII EscapesIV FiftyTwo HardCases ThirtyOne
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192




def code (m : Nat) : Nat :=
  (if m.testBit 0 then 1 else 0) +
  (if m.testBit 1 then 2 else 0) +
  (if m.testBit 2 then 4 else 0) +
  (if m.testBit 3 then 8 else 0) +
  (if m.testBit 4 then 16 else 0) +
  (if m.testBit 5 then 32 else 0) +
  (if m.testBit 6 then 64 else 0) +
  (if m.testBit 7 then 128 else 0) +
  (if m.testBit 8 then 256 else 0) +
  (if m.testBit 9 then 512 else 0) +
  (if m.testBit 10 then 1024 else 0)
def population (m : Nat) : Nat :=
  (m.testBit 0).toNat +
  (m.testBit 1).toNat +
  (m.testBit 2).toNat +
  (m.testBit 3).toNat +
  (m.testBit 4).toNat +
  (m.testBit 5).toNat +
  (m.testBit 6).toNat +
  (m.testBit 7).toNat +
  (m.testBit 8).toNat +
  (m.testBit 9).toNat +
  (m.testBit 10).toNat

theorem check_law : grid.all (fun m => (code m == m) && (population m == weight m) &&
    (m.testBit 4 == subset 16 m) && (m.testBit 10 == subset 1024 m)) = true := by decide +kernel

theorem readback_law (m : Nat) (h : m<2048) :
    code m=m ∧ population m=weight m ∧ m.testBit 4=subset 16 m ∧ m.testBit 10=subset 1024 m := by
  have z := List.all_eq_true.mp check_law m ((grid_law m).mpr h)
  simp only [Bool.and_eq_true,beq_iff_eq] at z
  exact ⟨z.1.1.1,z.1.1.2,z.1.2,z.2⟩

theorem positions_law (m : Nat) :
    (Pick m 1 ↔ m.testBit 0=true) ∧
    (Pick m 3 ↔ m.testBit 1=true) ∧
    (Pick m 5 ↔ m.testBit 2=true) ∧
    (Pick m 7 ↔ m.testBit 3=true) ∧
    (Pick m 9 ↔ m.testBit 4=true) ∧
    (Pick m 11 ↔ m.testBit 5=true) ∧
    (Pick m 13 ↔ m.testBit 6=true) ∧
    (Pick m 15 ↔ m.testBit 7=true) ∧
    (Pick m 17 ↔ m.testBit 8=true) ∧
    (Pick m 19 ↔ m.testBit 9=true) ∧
    (Pick m 21 ↔ m.testBit 10=true) := by
  norm_num [Pick]

theorem injective_law (a b : Nat) (ha : a<2048) (hb : b<2048)
    (same : ∀ w, Pick a w ↔ Pick b w) : a=b := by
  obtain ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10⟩ := positions_law a
  obtain ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10⟩ := positions_law b
  have h0 := Bool.eq_iff_iff.mpr (f0.symm.trans ((same 1).trans g0))
  have h1 := Bool.eq_iff_iff.mpr (f1.symm.trans ((same 3).trans g1))
  have h2 := Bool.eq_iff_iff.mpr (f2.symm.trans ((same 5).trans g2))
  have h3 := Bool.eq_iff_iff.mpr (f3.symm.trans ((same 7).trans g3))
  have h4 := Bool.eq_iff_iff.mpr (f4.symm.trans ((same 9).trans g4))
  have h5 := Bool.eq_iff_iff.mpr (f5.symm.trans ((same 11).trans g5))
  have h6 := Bool.eq_iff_iff.mpr (f6.symm.trans ((same 13).trans g6))
  have h7 := Bool.eq_iff_iff.mpr (f7.symm.trans ((same 15).trans g7))
  have h8 := Bool.eq_iff_iff.mpr (f8.symm.trans ((same 17).trans g8))
  have h9 := Bool.eq_iff_iff.mpr (f9.symm.trans ((same 19).trans g9))
  have h10 := Bool.eq_iff_iff.mpr (f10.symm.trans ((same 21).trans g10))
  have q : code a=code b := by
    unfold code
    rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10]
  exact (readback_law a ha).1.symm.trans (q.trans (readback_law b hb).1)
end ElevenLabels
