import FourSigns
import ImageForm
import ConicClock
import WallTimes
import TimeBoxes
import ClockFaces
import ThreeKnots
import Secants
noncomputable section
namespace Parabola
open ClockAlgebra ClockRank Crossings FourSigns ImageForm ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots Secants
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192




def SmallTurn (p : Q) := 1/5 < qb p ∧ qb p < 7/5 ∧ -(1/100)<qc p ∧ qc p<1/100

theorem up_law (p : Q) (h : SmallTurn p) : Rising p flat := by
  intro s t l g r
  obtain ⟨hp,_,lo,hi⟩ := h
  have a : 0≤s+t := by linarith
  have b : s+t≤2 := by linarith
  have pos : 0<qb p + qc p*(s+t) := by nlinarith
  have e : stride p flat s t = (t-s)*(qb p+qc p*(s+t)) := by
    simp only [stride,val,flat,qa,qb,qc,mkQ];ring
  rw [e]
  exact mul_pos (by linarith) pos

theorem small_law (a b c : K) (x : 0≤a) (y : a<b) (z : b<c) (v : c≤1) :
    (SmallTurn (fit originX a b c) ∧ 1/1000<qc (fit originX a b c)) ∧
    (SmallTurn (fit originY a b c) ∧ qc (fit originY a b c)<1/10000) := by
  obtain ⟨s,t,h,k⟩ := range_law a b x y (by linarith)
  obtain ⟨m,n,u,i⟩ := rate_law a b c x y z v
  have e : 0≤a+b := by linarith
  have f : a+b≤2 := by linarith
  simp only [SmallTurn,fit,curve,mkQ,qb,qc]
  refine ⟨⟨⟨?_,?_,?_,?_⟩,?_⟩,⟨⟨?_,?_,?_,?_⟩,?_⟩⟩ <;> nlinarith

theorem parabola_law (p q : Q)
    (x : SmallTurn p ∧ 1/1000<qc p) (y : SmallTurn q ∧ qc q<1/10000) :
    Allowed p q flat ∧ Drawn p q flat ∧ outline p q flat=0 := by
  have vol : volume p q flat ≠ 0 := by
    have a := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (show (1:K)/1000≤qc p from x.2.le) y.1.1
      (by norm_num) (by linarith [x.2])
    have j := mul_lt_mul_of_pos_left y.2 (show 0<qb p by linarith [x.1.1])
    have k := mul_lt_mul_of_pos_right x.1.2.1 (show (0:K)<1/10000 by norm_num)
    simp only [volume,inner3,perp,flat,qa,qb,qc,mkQ] at *
    linarith
  refine ⟨⟨flat_law,up_law _ x.1,up_law _ y.1⟩,drawing_law _ _ _ flat_law vol,?_⟩
  rw [outline_law]
  norm_num [area,flat,qa,qb,qc,mkQ]
end Parabola
