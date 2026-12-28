import FourSigns
import ImageForm
import ConicClock
import WallTimes
import TimeBoxes
import ClockFaces
import ThreeKnots
noncomputable section
namespace Secants
open ClockAlgebra ClockRank Crossings FourSigns ImageForm ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192


def sec (p : Q) (a b : K) :=
  slopeGap p base a b / (val base a*val base b)

def turnRate (p : Q) (a b c : K) :=
  (turn p base b-sec p a b*val base b*step base a c)/(val base b*val base c)

def fit (p : Q) (a b c : K) :=
  curve (ratio p base a) (sec p a b) (turnRate p a b c) a b

def flat : Q :=
  mkQ 1 0 0

theorem flat_law : Legal flat := by
  intro t _ _
  norm_num [flat,val,qa,qb,qc,mkQ]

theorem first_law (p : Q) (a b : K) (x : 0≤a) (y : a<b) (z : b≤1) :
    ratio p base b-ratio p base a = (b-a)*sec p a b := by
  have h := (base_law a x (by linarith)).ne'
  have j := (base_law b (by linarith) z).ne'
  unfold ratio sec
  rw [div_sub_div _ _ j h,mul_comm (val base b) (val p a),ImageForm.motion_law,mul_comm (val base b),mul_div_assoc]

theorem second_law (p : Q) (a b c : K) (x : 0≤a) (y : a<b) (z : b<c) (v : c≤1) :
    sec p b c = sec p a b+(c-a)*turnRate p a b c := by
  have A := (base_law a x (by linarith)).ne'
  have B := (base_law b (by linarith) (by linarith)).ne'
  have C := (base_law c (by linarith) v).ne'
  have e : sec p a b*(val base a*val base b)=slopeGap p base a b := div_mul_cancel₀ _ (mul_ne_zero A B)
  have j := change_law p base a b c
  have h := difference_law base a c
  unfold turnRate
  rw [show sec p b c = slopeGap p base b c/(val base b*val base c) from rfl]
  apply (div_eq_iff (mul_ne_zero B C)).mpr
  rw [add_mul,mul_assoc (c-a),div_mul_cancel₀ _ (mul_ne_zero B C)]
  linarith only [e,j,congrArg (fun w => sec p a b * val base b*w) h]

theorem interpolate_law (p : Q) (a b c : K) (x : 0≤a) (y : a<b) (z : b<c) (v : c≤1) :
    ratio (fit p a b c) flat a=ratio p base a ∧
    ratio (fit p a b c) flat b=ratio p base b ∧
    ratio (fit p a b c) flat c=ratio p base c := by
  have unit (t : K) : val flat t=1 := by norm_num [flat,val,mkQ,qa,qb,qc]
  have A := Secants.first_law p a b x y (by linarith)
  have B := Secants.first_law p b c (by linarith) z v
  rw [Secants.second_law p a b c x y z v] at B
  have pos (t : K) : ratio (fit p a b c) flat t =
      ratio p base a+(t-a)*(sec p a b+turnRate p a b c*(t-b)) := by
    rw [ratio,unit,div_one,fit,position_law]
  rw [pos,pos,pos]
  constructor
  · ring
  constructor <;> linarith

theorem size_law (a : K) (lo : 0≤a) (hi : a≤1) :
    1320000000000<val base a ∧ val base a<1330000000000 := by
  norm_num [val,base,qa,qb,qc,mkQ]
  constructor <;> nlinarith

theorem range_law (a b : K) (x : 0≤a) (y : a<b) (z : b≤1) :
    1<sec originX a b ∧ sec originX a b<6/5 ∧ 2/5<sec originY a b ∧ sec originY a b<1/2 := by
  have A := size_law a x (by linarith)
  have B := size_law b (by linarith) z
  have j := base_law a x (by linarith)
  have k := base_law b (by linarith) z
  have pos := mul_pos j k
  have lo := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos A.1.le B.1 (by norm_num) j
  have hi := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos A.2.le B.2 k.le (by norm_num)
  have ab : 0≤a*b := by nlinarith
  have ba : a*b≤1 := by nlinarith
  unfold sec
  rw [lt_div_iff₀ pos,div_lt_iff₀ pos,lt_div_iff₀ pos,div_lt_iff₀ pos]
  have g : 1930000000000000000000000<slopeGap originX base a b ∧
      slopeGap originX base a b<1940000000000000000000000 ∧
      790000000000000000000000<slopeGap originY base a b ∧
      slopeGap originY base a b<800000000000000000000000 := by
    norm_num [slopeGap,originX,originY,base,qa,qb,qc,mkQ]
    constructor
    · linarith
    constructor
    · linarith
    constructor <;> linarith
  obtain ⟨g1,g2,g3,g4⟩ := g
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [lo,hi,g1,g2,g3,g4]

theorem rate_law (a b c : K) (x : 0≤a) (y : a<b) (z : b<c) (v : c≤1) :
    1/1000<turnRate originX a b c ∧ turnRate originX a b c<1/100 ∧
    -(1/100)<turnRate originY a b c ∧ turnRate originY a b c<1/10000 := by
  obtain ⟨A,B,C,E⟩ := range_law a b x y (by linarith)
  obtain ⟨f,g⟩ := size_law b (by linarith) (by linarith)
  obtain ⟨i,j⟩ := size_law c (by linarith) v
  have bp := base_law b (by linarith) (by linarith)
  have cp := base_law c (by linarith) v
  have pos := mul_pos bp cp
  have lo := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos f.le i (by norm_num) bp
  have hi := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos g.le j cp.le (by norm_num)
  have measurements : 1390000000000000000000<turn originX base b ∧ turn originX base b<1410000000000000000000 ∧
      -280000000000000000000<turn originY base b ∧ turn originY base b< -269000000000000000000 ∧
      620000000< -step base a c ∧ -step base a c<630000000 := by
    norm_num [turn,step,originX,originY,base,mkQ,qa,qb,qc]
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith
  obtain ⟨tx,ux,ty,uy,s,t⟩ := measurements
  have lb := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (show (1:K)≤sec originX a b by linarith) f (by norm_num) (by linarith)
  have ub := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos B.le g bp.le (by norm_num)
  have vb := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos E.le g bp.le (by norm_num)
  have m := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos lb.le s (by norm_num) (by linarith)
  have r := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos ub.le t (by linarith) (by norm_num)
  have j1 := mul_pos (mul_pos (show 0<sec originY a b by linarith) bp) (show 0< -step base a c by linarith)
  have j2 := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos vb.le t (by linarith) (by norm_num)
  unfold turnRate
  rw [lt_div_iff₀ pos,div_lt_iff₀ pos,lt_div_iff₀ pos,div_lt_iff₀ pos]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [lo,hi,m,r,j1,j2,tx,ux,ty,uy]
end Secants
