import Crossings
noncomputable section
namespace FourSigns
open ClockAlgebra ClockRank Crossings
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192


def probe (p d : Q) (w i : K) :=
  swing 10 p d w (i / 2000000000)

def chord (p q d : Q) (t : K) :=
  100000*val q t - 40903*val p t - 36372*val d t

theorem left_law (p q d : Q) (h : 0 < qa d)
    (s0 : 0 ≤ probe p d 1 21083750)
    (s1 : probe p d 9 745691650 ≤ 0)
    (s2 : 0 ≤ probe p d 15 1288737950)
    (s3 : probe p d 21 1831433450 ≤ 0)
    (s4 : probe q d 9 312700748 ≤ 0)
    (s5 : 0 ≤ probe q d 11 755279190)
    (s6 : probe q d 13 1197832730 ≤ 0)
    (s7 : 0 ≤ probe q d 15 1640361370) :
    chord p q d 0 < 0 := by
  unfold probe swing chord val at *
  linarith only [s0,s1,s2,s3,s4,s5,s6,s7,h]

theorem center_law (p q d : Q) (h : 0 < qa d)
    (s0 : 0 ≤ probe p d 1 21083750)
    (s1 : probe p d 9 745691650 ≤ 0)
    (s2 : 0 ≤ probe p d 15 1288737950)
    (s3 : probe p d 21 1831433450 ≤ 0)
    (s4 : probe q d 9 312700748 ≤ 0)
    (s5 : 0 ≤ probe q d 11 755279190)
    (s6 : probe q d 13 1197832730 ≤ 0)
    (s7 : 0 ≤ probe q d 15 1640361370) :
    0 < chord p q d (1/2) := by
  unfold probe swing chord val at *
  linarith only [s0,s1,s2,s3,s4,s5,s6,s7,h]

theorem right_law (p q d : Q) (h : 0 < qa d)
    (s0 : 0 ≤ probe p d 1 21083750)
    (s1 : probe p d 9 745691650 ≤ 0)
    (s2 : 0 ≤ probe p d 15 1288737950)
    (s3 : 0 ≤ probe p d 21 1831433470)
    (s4 : probe q d 9 312700748 ≤ 0)
    (s5 : 0 ≤ probe q d 11 755279190)
    (s6 : probe q d 13 1197832730 ≤ 0)
    (s7 : probe q d 15 1640361350 ≤ 0) :
    chord p q d 1 < 0 := by
  unfold probe swing chord val at *
  linarith only [s0,s1,s2,s3,s4,s5,s6,s7,h]

theorem far_law (p q d : Q) (h : 0 < qa d)
    (s0 : probe p d 1 21083729 ≤ 0)
    (s1 : 0 ≤ probe p d 9 745691670)
    (s2 : probe p d 15 1288737930 ≤ 0)
    (s3 : 0 ≤ probe p d 21 1831433470)
    (s4 : probe q d 9 312700748 ≤ 0)
    (s5 : 0 ≤ probe q d 11 755279190)
    (s6 : probe q d 13 1197832730 ≤ 0)
    (s7 : 0 ≤ probe q d 15 1640361370) :
    val d 2000 < 0 := by
  unfold probe swing val at *
  linarith only [s0,s1,s2,s3,s4,s5,s6,s7,h]
end FourSigns
