import FourSigns
import ImageForm
import ConicClock
import WallTimes
noncomputable section
namespace TimeBoxes
open ClockAlgebra ClockRank Crossings FourSigns ImageForm ConicClock WallTimes
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192




def Guide (x : Q) (w l u f : K) (j : Int) :=
  0≤l ∧ u≤2000000000 ∧ l≤20*Crossings.cast j-10 ∧ 20*Crossings.cast j+10≤u ∧
  l+2≤f ∧ f+3≤u ∧ 20*Crossings.cast j-10≤f ∧ f+1≤20*Crossings.cast j+10 ∧
  probe x base w f<0 ∧ 0<probe x base w (f+1)
def Box (p d : Q) (w l u : K) := probe p d w l ≤ 0 ∧ 0 ≤ probe p d w u

theorem clock_law (n : Nat) (g : 8≤n) (a b f l u : K) (j : Int)
    (d : l≤20*Crossings.cast j-10) (e : 20*Crossings.cast j+10≤u)
    (s : l+2≤f) (t : f+3≤u)
    (r : 20*Crossings.cast j-10≤f) (k : f+1≤20*Crossings.cast j+10)
    (v : f < 2000000000*a) (y : 2000000000*a < f+1) (c : CoPrint n a b) :
    l ≤ 2000000000*b ∧ 2000000000*b ≤ u := by
  by_cases h : 9≤n
  · obtain ⟨q,z⟩ := close_law n h _ _ c
    constructor <;> linarith
  have h8 : n=8 := by omega
  subst n
  obtain ⟨i,p,q⟩ := c
  have left := (separate_law i (j-1) _ _ p q).2
  have right := (separate_law i j _ _ p q).1
  unfold Crossings.cast at *
  push_cast at *
  have v1 := left (by linarith)
  have v2 := right (by linarith)
  constructor <;> linarith

theorem box_law (n : Nat) (g : 8≤n) (x p d : Q) (rise : Rising x base)
    (leg : Legal d) (inc : Rising p d) (w l u f : K) (j : Int)
    (z : Guide x w l u f j) (c : Agrees n x p d w) : Box p d w l u := by
  obtain ⟨A,B,C,D,E,F,G,H,I,J⟩ := z
  obtain ⟨a,b,ha,⟨r,s,y⟩,h⟩ := c
  obtain ⟨q,m⟩ := bound_law x base base_law rise w (f/2000000000) ((f+1)/2000000000)
    a ha (by linarith) (by linarith) I (by linarith) J
  obtain ⟨lo,hi⟩ := clock_law n g a b f l u j C D E F G H (by linarith) (by linarith) h
  constructor
  · unfold probe
    rcases lt_or_eq_of_le (show l/2000000000 ≤ b by linarith) with z|z
    · exact ((travel_law _ _ leg inc w _ _ (by linarith) z s).2 y).le
    rw [z,y]
  · unfold probe
    rcases lt_or_eq_of_le (show b ≤ u/2000000000 by linarith) with z|z
    · exact ((travel_law _ _ leg inc w _ _ r z (by linarith)).1 y).le
    rw [←z,y]

theorem visit_law (p d : Q) (w l u : K) (z : 0≤l) (o : l<u) (b : u≤1)
    (x : swing 10 p d w l<0) (y : 0<swing 10 p d w u) :
    ∃ t : K, Hit p d w t ∧ l≤t ∧ t≤u := by
  obtain ⟨t,⟨a,c⟩,k⟩ := intermediate_value_Icc o.le (continuous_law 10 p d w).continuousOn ⟨x.le,y.le⟩
  exact ⟨t,⟨by linarith,by linarith,k⟩,a,c⟩

def Nested (n : Nat) (m : Int) :=
  ∃ j : Int, (2*j-1)*10000000 ≤ (2*m-1)*10^n ∧ (2*m+1)*10^n ≤ (2*j+1)*10000000

theorem nesting_law (n : Nat) (m : Int) (c : Nested n m) (a b : K)
    (l : 2*Crossings.cast m-1≤20000000*a) (u : 20000000*a≤2*Crossings.cast m+1)
    (g : 2*Crossings.cast m-1≤20000000*b) (h : 20000000*b≤2*Crossings.cast m+1) :
    CoPrint n a b := by
  obtain ⟨j,r,s⟩ := c
  have i : (2*(j:K)-1)*10000000 ≤ (2*(m:K)-1)*10^n := by exact_mod_cast r
  have k : (2*(m:K)+1)*10^n ≤ (2*(j:K)+1)*10000000 := by exact_mod_cast s
  have p : (0:K)≤10^n := by positivity
  unfold Crossings.cast at *
  refine ⟨j,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> unfold Crossings.cast
  all_goals linarith [mul_le_mul_of_nonneg_right l p,mul_le_mul_of_nonneg_right u p,
    mul_le_mul_of_nonneg_right g p,mul_le_mul_of_nonneg_right h p]

def Brackets (x p : Q) (w : K) (m : Int) :=
  1≤m ∧ m≤9999999 ∧
  swing 10 x base w ((2*Crossings.cast m-1)/20000000)<0 ∧
  0<swing 10 x base w ((2*Crossings.cast m+1)/20000000) ∧
  swing 10 p rivalD w ((2*Crossings.cast m-1)/20000000)<0 ∧
  0<swing 10 p rivalD w ((2*Crossings.cast m+1)/20000000)

theorem lower_law (n : Nat) (m : Int) (x p : Q) (w : K)
    (c : Nested n m) (z : Brackets x p w m) : Agrees n x p rivalD w := by
  obtain ⟨l,u,f,g,r,s⟩ := z
  have t : 1≤Crossings.cast m := by unfold Crossings.cast;exact_mod_cast l
  have v : Crossings.cast m≤9999999 := by unfold Crossings.cast;exact_mod_cast u
  let i := (2*Crossings.cast m-1)/20000000
  let j := (2*Crossings.cast m+1)/20000000
  have lo : 0≤ i := by unfold i;linarith
  have o : i<j := by unfold i j;linarith
  have hi : j≤1 := by unfold j;linarith
  obtain ⟨a,ha,al,ah⟩ := TimeBoxes.visit_law _ _ _ _ _ lo o hi f g
  obtain ⟨b,hb,bl,bh⟩ := TimeBoxes.visit_law _ _ _ _ _ lo o hi r s
  unfold i j at *
  exact ⟨a,b,ha,hb,nesting_law n m c a b (by linarith) (by linarith) (by linarith) (by linarith)⟩
end TimeBoxes
