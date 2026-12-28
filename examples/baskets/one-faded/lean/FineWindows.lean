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
namespace FineWindows
open ClockAlgebra ClockRank Crossings FourSigns ImageForm ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192


def point (p d : Q) (w i : K) :=
  swing 10 p d w (i / 20000000000000)

theorem closer_law (n : Nat) (g : 13≤n) (a b : K) (h : CoPrint n a b) :
    20000000000000*a-2≤20000000000000*b ∧ 20000000000000*b≤20000000000000*a+2 := by
  obtain ⟨j,⟨l,r⟩,⟨u,v⟩⟩ := h
  have k : (10000000000000:K) ≤ 10^n := by
    have e := pow_le_pow_right₀ (show (1:K) ≤ 10 by norm_num) g
    norm_num at e; exact e
  constructor
  · by_contra! bad
    have q := mul_nonneg (show (0:K)≤10^n-10000000000000 by linarith) (show 0≤a-b by linarith)
    linarith
  · by_contra! bad
    have q := mul_nonneg (show (0:K)≤10^n-10000000000000 by linarith) (show 0≤b-a by linarith)
    linarith

def Narrow (x : Q) (w l u f : K) (j : Int) :=
  0≤l ∧ u≤20000000000000 ∧ l≤20*Crossings.cast j-10 ∧ 20*Crossings.cast j+10≤u ∧
  l+2≤f ∧ f+3≤u ∧ 20*Crossings.cast j-10≤f ∧ f+1≤20*Crossings.cast j+10 ∧
  point x base w f<0 ∧ 0<point x base w (f+1)
def Bin (p d : Q) (w l u : K) := point p d w l ≤ 0 ∧ 0 ≤ point p d w u

theorem timer_law (n : Nat) (g : 12≤n) (a b f l u : K) (j : Int)
    (d : l≤20*Crossings.cast j-10) (e : 20*Crossings.cast j+10≤u)
    (s : l+2≤f) (t : f+3≤u)
    (r : 20*Crossings.cast j-10≤f) (k : f+1≤20*Crossings.cast j+10)
    (v : f < 20000000000000*a) (y : 20000000000000*a < f+1) (c : CoPrint n a b) :
    l ≤ 20000000000000*b ∧ 20000000000000*b ≤ u := by
  by_cases h : 13≤n
  · obtain ⟨q,z⟩ := closer_law n h _ _ c
    constructor <;> linarith
  have h8 : n=12 := by omega
  subst n
  obtain ⟨i,p,q⟩ := c
  have left := (Crossings.separate_law i (j-1) _ _ p q).2
  have right := (Crossings.separate_law i j _ _ p q).1
  unfold Crossings.cast at *
  push_cast at *
  have v1 := left (by linarith)
  have v2 := right (by linarith)
  constructor <;> linarith

theorem bin_law (n : Nat) (g : 12≤n) (x p d : Q) (rise : Rising x base)
    (leg : Legal d) (inc : Rising p d) (w l u f : K) (j : Int)
    (z : Narrow x w l u f j) (c : Agrees n x p d w) : Bin p d w l u := by
  obtain ⟨A,B,C,D,E,F,G,H,I,J⟩ := z
  obtain ⟨a,b,ha,⟨r,s,y⟩,h⟩ := c
  obtain ⟨q,m⟩ := bound_law x base base_law rise w (f/20000000000000) ((f+1)/20000000000000)
    a ha (by linarith) (by linarith) I (by linarith) J
  obtain ⟨lo,hi⟩ := timer_law n g a b f l u j C D E F G H (by linarith) (by linarith) h
  constructor
  · unfold point
    rcases lt_or_eq_of_le (show l/20000000000000 ≤ b by linarith) with z|z
    · exact ((travel_law _ _ leg inc w _ _ (by linarith) z s).2 y).le
    rw [z,y]
  · unfold point
    rcases lt_or_eq_of_le (show b ≤ u/20000000000000 by linarith) with z|z
    · exact ((travel_law _ _ leg inc w _ _ r z (by linarith)).1 y).le
    rw [←z,y]

theorem bounds_law :
  Narrow originX 1 210837310170 210837310190 210837310175 10541865509 ∧
  Narrow originX 5 3834657790589 3834657790610 3834657790591 191732889530 ∧
  Narrow originX 9 7456916675730 7456916675750 7456916675746 372845833787 ∧
  Narrow originX 15 12887379393688 12887379393710 12887379393690 644368969685 ∧
  Narrow originX 21 18314334641510 18314334641532 18314334641529 915716732076 ∧
  Narrow originY 9 3127007502170 3127007502190 3127007502179 156350375109 ∧
  Narrow originY 11 7552791711550 7552791711570 7552791711561 377639585578 ∧
  Narrow originY 13 11978327434828 11978327434850 11978327434830 598916371742 ∧
  Narrow originY 15 16403613666350 16403613666370 16403613666364 820180683318 := by
  norm_num [Narrow,point,swing,originX,originY,base,val,mkQ,qa,qb,qc,Crossings.cast]
end FineWindows
