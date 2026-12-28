import FourSigns
import ImageForm
import ConicClock
import WallTimes
import TimeBoxes
import ClockFaces
noncomputable section
namespace FourY
open ClockAlgebra ClockRank Crossings FourSigns ImageForm ConicClock WallTimes TimeBoxes ClockFaces
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192


def strip (q d : Q) (w t : K) :=
  2000000*val q t-(40903*w+727440)*val d t

def slant (d : Q) :=
  11662748853839800000000000000000*qa d+87504833957299808567391808600000000*qb d+688291730838134320154544797907099800827*qc d

theorem squeeze_law (q d : Q)
    (l0 : probe q d 9 312700748 ≤ 0)
    (r1 : 0 ≤ probe q d 11 755279190)
    (l2 : probe q d 13 1197832730 ≤ 0)
    (r3 : 0 ≤ probe q d 15 1640361370) :
    slant d ≤ 0 := by
  unfold probe swing slant val at *
  linarith

theorem first_law (q d : Q) (x : 0<qa d) (y : 0<val d 1)
    (l0 : probe q d 9 312700748 ≤ 0)
    (r1 : 0 ≤ probe q d 11 755279190)
    (l2 : probe q d 13 1197832730 ≤ 0)
    (r3 : 0 ≤ probe q d 15 1640361370) :
    strip q d 1 (21083750/2000000000) < 0 := by
  unfold probe swing strip val at *
  linarith

theorem inside_law (q d : Q) (x : 0<qa d) (y : 0<val d 1)
    (r0 : 0 ≤ probe q d 9 312700770)
    (r1 : 0 ≤ probe q d 11 755279190)
    (l2 : probe q d 13 1197832730 ≤ 0)
    (r3 : 0 ≤ probe q d 15 1640361370) :
    0 < strip q d 9 (745691650/2000000000) := by
  unfold probe swing strip val at *
  linarith

theorem last_law (q d : Q) (x : 0<qa d) (y : 0<val d 1)
    (r0 : 0 ≤ probe q d 9 312700770)
    (l1 : probe q d 11 755279169 ≤ 0)
    (r2 : 0 ≤ probe q d 13 1197832750)
    (l3 : probe q d 15 1640361350 ≤ 0) :
    strip q d 21 (1831433470/2000000000) < 0 := by
  unfold probe swing strip val at *
  linarith

theorem positive_law (d : Q) (h : 0<qa d) (z : slant d ≤ 0) : 0<area d := by
  have p := mul_nonpos_of_nonneg_of_nonpos h.le z
  unfold slant at p
  have s := sq_nonneg (688291730838134320154544797907099800827*qb d + 175009667914599617134783617200000000*qa d)
  have t := mul_pos h h
  unfold area
  linarith only [p,s,t]

theorem triple_law (p q d : Q) (a b c : K) :
    stride p d a b*chord p q d c + stride p d b c*chord p q d a - stride p d a c*chord p q d b =
      100000*(b-a)*(c-b)*(c-a)*volume p q d := by
  unfold stride chord volume inner3 perp val
  simp only [qa,qb,qc,mkQ];ring

theorem separate_law (p q d : Q) (h : Rising p d) (a b c : K) (h0 : 0 ≤ a)
    (x : a < b) (y : b < c) (h1 : c ≤ 1) (l : chord p q d a < 0)
    (m : 0 < chord p q d b) (r : chord p q d c < 0) : volume p q d ≠ 0 := by
  have f := mul_neg_of_pos_of_neg (h a b h0 x (by linarith)) r
  have g := mul_neg_of_pos_of_neg (h b c (by linarith) y h1) l
  have k := mul_pos (h a c h0 (by linarith) h1) m
  intro z
  have e := FourY.triple_law p q d a b c
  rw [z] at e
  linarith only [f,g,k,e]
end FourY
