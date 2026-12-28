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
namespace SwapY
open ClockAlgebra ClockRank Crossings FourSigns ImageForm ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192


def altX : Q :=
  mkQ 38366464107000 1103468977938000 (-784083424000)

def altD : Q :=
  mkQ 1000000000000000 (-1900000000000) 956713920

def omit9 : Q :=
  mkQ 379349185042719 451145368823284 (-800029177624)

def omit11 : Q :=
  mkQ 379349110356651 451145584585790 (-800181219730)

def omit13 : Q :=
  mkQ 379349090860541 451145733051293 (-800333253300)

def omit15 : Q :=
  mkQ 379349081884363 451145814231116 (-800485278299)

def Cell (n : Nat) (m : Int) :=
  ∃ j : Int, (2*j-1)*100000000000 ≤ (2*m-1)*10^n ∧ (2*m+1)*10^n ≤ (2*j+1)*100000000000

theorem align_law (n : Nat) (m : Int) (c : Cell n m) (a b : K)
    (l : 2*Crossings.cast m-1≤200000000000*a) (u : 200000000000*a≤2*Crossings.cast m+1)
    (g : 2*Crossings.cast m-1≤200000000000*b) (h : 200000000000*b≤2*Crossings.cast m+1) :
    CoPrint n a b := by
  obtain ⟨j,r,s⟩ := c
  have i : (2*(j:K)-1)*100000000000 ≤ (2*(m:K)-1)*10^n := by exact_mod_cast r
  have k : (2*(m:K)+1)*10^n ≤ (2*(j:K)+1)*100000000000 := by exact_mod_cast s
  have p : (0:K)≤10^n := by positivity
  unfold Crossings.cast at *
  refine ⟨j,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> unfold Crossings.cast
  all_goals linarith [mul_le_mul_of_nonneg_right l p,mul_le_mul_of_nonneg_right u p,
    mul_le_mul_of_nonneg_right g p,mul_le_mul_of_nonneg_right h p]

def Window (x p : Q) (w : K) (m : Int) :=
  1≤m ∧ m≤99999999999 ∧
  swing 10 x base w ((2*Crossings.cast m-1)/200000000000)<0 ∧
  0<swing 10 x base w ((2*Crossings.cast m+1)/200000000000) ∧
  swing 10 p altD w ((2*Crossings.cast m-1)/200000000000)<0 ∧
  0<swing 10 p altD w ((2*Crossings.cast m+1)/200000000000)

theorem lower_law (n : Nat) (m : Int) (x p : Q) (w : K)
    (c : Cell n m) (z : Window x p w m) : Agrees n x p altD w := by
  obtain ⟨l,u,f,g,r,s⟩ := z
  have t : 1≤Crossings.cast m := by unfold Crossings.cast;exact_mod_cast l
  have v : Crossings.cast m≤99999999999 := by unfold Crossings.cast;exact_mod_cast u
  let i := (2*Crossings.cast m-1)/200000000000
  let j := (2*Crossings.cast m+1)/200000000000
  have lo : 0≤ i := by unfold i;linarith
  have o : i<j := by unfold i j;linarith
  have hi : j≤1 := by unfold j;linarith
  obtain ⟨a,ha,al,ah⟩ := TimeBoxes.visit_law _ _ _ _ _ lo o hi f g
  obtain ⟨b,hb,bl,bh⟩ := TimeBoxes.visit_law _ _ _ _ _ lo o hi r s
  unfold i j at *
  exact ⟨a,b,ha,hb,align_law n m c a b (by linarith) (by linarith) (by linarith) (by linarith)⟩

theorem common_law : Legal altD ∧ Rising altX altD := by
  constructor
  · intro t a b
    simp only [altD,val,qa,qb,qc,mkQ]
    nlinarith [sq_nonneg t]
  apply rise_law
  intro s t a b c
  have lo : 0≤s*t := by nlinarith
  have hi : s*t≤1 := by nlinarith
  norm_num [slopeGap,altX,altD,mkQ,qa,qb,qc]
  linarith

theorem omit9_law : Allowed altX omit9 altD ∧ Oval altX omit9 altD := by
  obtain ⟨leg,inc⟩ := common_law
  refine ⟨⟨leg,inc,rise_law _ _ ?_⟩,drawing_law _ _ _ leg ?_,?_⟩
  · intro s t a b c
    have lo : 0≤s*t := by nlinarith
    have hi : s*t≤1 := by nlinarith
    norm_num [slopeGap,omit9,altD,mkQ,qa,qb,qc]
    linarith
  · norm_num [volume,inner3,perp,altX,altD,omit9,qa,qb,qc,mkQ]
  · rw [outline_law]
    norm_num [area,volume,inner3,perp,altX,altD,omit9,qa,qb,qc,mkQ]

theorem omit11_law : Allowed altX omit11 altD ∧ Oval altX omit11 altD := by
  obtain ⟨leg,inc⟩ := common_law
  refine ⟨⟨leg,inc,rise_law _ _ ?_⟩,drawing_law _ _ _ leg ?_,?_⟩
  · intro s t a b c
    have lo : 0≤s*t := by nlinarith
    have hi : s*t≤1 := by nlinarith
    norm_num [slopeGap,omit11,altD,mkQ,qa,qb,qc]
    linarith
  · norm_num [volume,inner3,perp,altX,altD,omit11,qa,qb,qc,mkQ]
  · rw [outline_law]
    norm_num [area,volume,inner3,perp,altX,altD,omit11,qa,qb,qc,mkQ]

theorem omit13_law : Allowed altX omit13 altD ∧ Oval altX omit13 altD := by
  obtain ⟨leg,inc⟩ := common_law
  refine ⟨⟨leg,inc,rise_law _ _ ?_⟩,drawing_law _ _ _ leg ?_,?_⟩
  · intro s t a b c
    have lo : 0≤s*t := by nlinarith
    have hi : s*t≤1 := by nlinarith
    norm_num [slopeGap,omit13,altD,mkQ,qa,qb,qc]
    linarith
  · norm_num [volume,inner3,perp,altX,altD,omit13,qa,qb,qc,mkQ]
  · rw [outline_law]
    norm_num [area,volume,inner3,perp,altX,altD,omit13,qa,qb,qc,mkQ]

theorem omit15_law : Allowed altX omit15 altD ∧ Oval altX omit15 altD := by
  obtain ⟨leg,inc⟩ := common_law
  refine ⟨⟨leg,inc,rise_law _ _ ?_⟩,drawing_law _ _ _ leg ?_,?_⟩
  · intro s t a b c
    have lo : 0≤s*t := by nlinarith
    have hi : s*t≤1 := by nlinarith
    norm_num [slopeGap,omit15,altD,mkQ,qa,qb,qc]
    linarith
  · norm_num [volume,inner3,perp,altX,altD,omit15,qa,qb,qc,mkQ]
  · rw [outline_law]
    norm_num [area,volume,inner3,perp,altX,altD,omit15,qa,qb,qc,mkQ]
end SwapY
