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
noncomputable section
namespace FarSide
open ClockAlgebra ClockRank Crossings ImageForm FourSigns ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents BowForm Cap BandTable SwapY FourRivals TileChoice AllFour FineWindows OneAway Survival ExactCell
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192




def Frame (d : Q) :=
  val d 1200 < 0 ∧ -qa d < 100*qb d ∧ 100*qb d < qa d ∧
    -qa d < 50000*qc d ∧ 50000*qc d < qa d

def East (p d : Q) :=
  38336*val d 0 < 1000000*val p 0 ∧ 1000000*val p (1/2) < 590496*val d (1/2) ∧
    1143192*val d 1 < 1000000*val p 1

def North (q d : Q) :=
  1000000*val q 0 < 379360*val d 0 ∧ 605286*val d (1/2) < 1000000*val q (1/2) ∧
    1000000*val q 1 < 831284*val d 1

theorem discriminant_law (d : Q) (h : Legal d) (z : val d 1200 < 0) : 0<area d := by
  have a : 0<qa d := by simpa [val] using h 0 le_rfl (by norm_num)
  have b := mul_neg_of_pos_of_neg a z
  have s := sq_nonneg (qa d + 600*qb d)
  unfold val at b
  unfold area
  linarith only [b,s]

theorem verdict_law (p q d : Q) (ok : Allowed p q d) (f : Frame d) (x : East p d) (y : North q d) :
    Hyper p q d := by
  obtain ⟨a,b,c⟩ := x
  obtain ⟨u,v,w⟩ := y
  have l : chord p q d 0 < 0 := by unfold chord;linarith only [a,u,ok.1 0 le_rfl (by norm_num)]
  have m : 0 < chord p q d (1/2) := by unfold chord;linarith only [b,v,ok.1 (1/2) (by norm_num) (by norm_num)]
  have r : chord p q d 1 < 0 := by unfold chord;linarith only [c,w,ok.1 1 (by norm_num) le_rfl]
  have z := ConicClock.span_law p q d ok.2.1 l m r
  refine ⟨drawing_law _ _ _ ok.1 z,?_⟩
  rw [outline_law]
  exact mul_pos (mul_self_pos.mpr z) (discriminant_law d ok.1 f.1)
end FarSide
