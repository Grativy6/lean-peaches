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
import BandTable
import TileChoice
import SwapY
import FourRivals
import AllFour
import FineWindows
import OneAway
noncomputable section
namespace FineRates
open ClockAlgebra ClockRank Crossings FourSigns ImageForm ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents BowForm Cap BandTable TileChoice SwapY FourRivals AllFour FineWindows OneAway
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192




theorem finer_law (a b : K) (x : 0≤a) (y : a<b) (z : b≤1) :
    109/100<sec originX a b ∧ sec originX a b<112/100 ∧ 2/5<sec originY a b ∧ sec originY a b<1/2 := by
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

theorem steeper_law (a b c : K) (x : 0≤a) (y : a<b) (z : b<c) (v : c≤1) :
    129/100000<turnRate originX a b c ∧ turnRate originX a b c<14/10000 ∧
    -(1/100)<turnRate originY a b c ∧ turnRate originY a b c<1/10000 := by
  obtain ⟨A,B,C,E⟩ := finer_law a b x y (by linarith)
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
  have lb := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (show (109:K)/100≤sec originX a b by linarith) f (by norm_num) (by linarith)
  have ub := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos B.le g bp.le (by norm_num)
  have vb := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos E.le g bp.le (by norm_num)
  have m := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos lb.le s (by norm_num) (by linarith)
  have r := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos ub.le t (by linarith) (by norm_num)
  have j1 := mul_pos (mul_pos (show 0<sec originY a b by linarith) bp) (show 0< -step base a c by linarith)
  have j2 := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos vb.le t (by linarith) (by norm_num)
  unfold turnRate
  rw [lt_div_iff₀ pos,div_lt_iff₀ pos,lt_div_iff₀ pos,div_lt_iff₀ pos]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [lo,hi,m,r,j1,j2,tx,ux,ty,uy]
end FineRates
