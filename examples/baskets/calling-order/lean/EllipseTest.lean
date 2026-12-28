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
noncomputable section
namespace EllipseTest
open ClockAlgebra ClockRank Crossings ImageForm FourSigns ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents BowForm Cap BandTable SwapY FourRivals TileChoice AllFour FineWindows OneAway Survival ExactCell FarSide Landmarks Layouts FieldTest
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192


def z0 (p d : Q) :=
  qb p*qa d-qa p*qb d

def z1 (p d : Q) :=
  qc p*qa d-qa p*qc d

def z2 (p d : Q) :=
  qc p*qb d-qb p*qc d

def Climb (p d : Q) := z1 p d < 0 ∧ 0 < z2 p d ∧ 0 < z0 p d + 2*z1 p d

def GoodOval (p q d : Q) :=
  0 < qa d+qb d ∧ qb d < 0 ∧ 0 < qc d ∧ Climb p d ∧ Climb q d ∧
  volume p q d ≠ 0 ∧ area d < 0

theorem climb_law (p d : Q) (h : Climb p d) : Rising p d := by
  obtain ⟨a,b,c⟩ := h
  apply rise_law
  intro s t l u r
  have g := mul_nonneg b.le (mul_nonneg l (show 0≤t by linarith))
  have j := mul_le_mul_of_nonpos_left (show s+t≤2 by linarith) a.le
  change 0 < z0 p d + z1 p d*(s+t)+z2 p d*s*t
  linarith

theorem ellipse_law (p q d : Q) (h : GoodOval p q d) : Allowed p q d ∧ Oval p q d := by
  obtain ⟨a,b,c,e,f,t,u⟩ := h
  have ok : Legal d := by
    intro s i j
    unfold val
    have y := mul_le_mul_of_nonpos_left j b.le
    have x := mul_nonneg c.le (mul_self_nonneg s)
    linarith
  refine ⟨⟨ok,climb_law _ _ e,climb_law _ _ f⟩,drawing_law _ _ _ ok t,?_⟩
  rw [outline_law]
  exact mul_neg_of_pos_of_neg (mul_self_pos.mpr t) u

theorem rival_law (m : Nat) (p q d : Q) (ok : GoodOval p q d)
    (ys : Across q d 9 156350375109 ∧ Across q d 11 377639585578 ∧ Across q d 13 598916371742)
    (xs : RecordX 12 (Pick m) p d) : Defeat m := by
  obtain ⟨a,b⟩ := EllipseTest.ellipse_law p q d ok
  exact ⟨p,q,d,a,b,xs,
    fun _ => mimic_law _ _ _ _ _ sourceY1_law ys.1,
    fun _ => mimic_law _ _ _ _ _ sourceY2_law ys.2.1,
    fun _ => mimic_law _ _ _ _ _ sourceY3_law ys.2.2,
    fun f => (f.2 rfl).elim⟩
end EllipseTest
