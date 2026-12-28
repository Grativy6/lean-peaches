import PairWholeGrid
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
noncomputable section
namespace PairArcBox
open PairStrips PairWholeGrid
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000
abbrev K := ℝ
def embed (u : Int) : K := (u : K)

def eval (c : Curve) (x y : K) :=
  (embed (aa c)*x+embed (bb c)*y+embed (dd c))*x +
    (embed (cc c)*y+embed (ee c))*y + embed (ff c)

def wall (k i : Num) :=
  embed (2*i+1) / embed (2*k)

def disc (c : Curve) :=
  bb c * bb c - 4 * aa c * cc c

def det (c : Curve) :=
  4*aa c*cc c*ff c + bb c*dd c*ee c - aa c*ee c*ee c - cc c*dd c*dd c - bb c*bb c*ff c

def InRange (x y : ℝ) :=
  844  ≤  x ∧ x  ≤  846 ∧ -86620651  ≤  1000000*y ∧ 1000000*y  ≤  -86168726

def InCell (k i j : Int) (x y : ℝ) :=
  (2*i-1:ℝ)  ≤  2*k*x ∧ 2*k*x  ≤  2*i+1 ∧ (2*j-1:ℝ)  ≤  2*k*y ∧ 2*k*y  ≤  2*j+1

def Interior (k i j : Int) (x y : ℝ) :=
  (2*i-1:ℝ) < 2*k*x ∧ 2*k*x < 2*i+1 ∧ (2*j-1:ℝ) < 2*k*y ∧ 2*k*y < 2*j+1

def World (x y : ℝ) := 838 ≤ x ∧ x ≤ 852 ∧ -89 ≤ y ∧ y ≤ -84

def Together (x y : ℝ) :=
    (eval original x y<0 ∧ eval rival x y<0) ∨ (0<eval original x y ∧ 0<eval rival x y)

theorem shapes_law : 0 < disc original ∧ disc rival < 0 ∧ det original ≠ 0 ∧ det rival ≠ 0 := by
  decide

theorem vertex_law (c : Curve) (i j k : Int) (hk : 1 ≤ k) :
    (value c (2*i+1) (2*j+1) (2*k):ℝ) = ((2*k:ℝ)^2) * eval c (wall k i) (wall k j) := by
  have pos : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  unfold value eval wall embed
  push_cast
  field_simp

theorem lift_law (i j k : Int) (hk : 1 ≤ k) (dig : Digit k) (r : rows k j)
    (g : onGrid k i j) : Together (wall k i) (wall k j) := by
  have pos : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have m : 0<(2*k:ℝ)^2 := by positivity
  rcases aligned_law k i j dig r g with ⟨a,b⟩|⟨a,b⟩
  · left
    have c := Int.cast_lt (R:=ℝ) |>.mpr a
    have d := Int.cast_lt (R:=ℝ) |>.mpr b
    rw [vertex_law _ _ _ _ hk,Int.cast_zero] at c d
    exact ⟨neg_of_mul_neg_right c m.le,neg_of_mul_neg_right d m.le⟩
  · right
    have c := Int.cast_pos (R:=ℝ) |>.mpr a
    have d := Int.cast_pos (R:=ℝ) |>.mpr b
    rw [vertex_law _ _ _ _ hk] at c d
    exact ⟨pos_of_mul_pos_right c m.le,pos_of_mul_pos_right d m.le⟩

theorem ordered_law (x y u v : ℝ) (p : World x y) (q : World u v)
    (hx : x ≤ u) (hy : v ≤ y) : eval original x y  ≤  eval original u v := by
  obtain ⟨a1,a2,a3,a4⟩ := p
  obtain ⟨b1,b2,b3,b4⟩ := q
  have xx := mul_nonneg (show 0 ≤ u-x by linarith)
    (show 0 ≤ 290*(x+u)-1623*v-198825 by linarith)
  have yy := mul_nonneg (show 0 ≤ y-v by linarith)
    (show 0 ≤ 1623*x+245*(y+v)-274110 by linarith)
  norm_num [eval,original,conic,aa,bb,cc,dd,ee,ff,embed]
  linarith only [xx,yy]

theorem range_law (x y : ℝ) (k i j u v : Int)
    (hk : 1 ≤ k) (dig : Digit k) (ok : InRange x y) (cell : InCell k i j x y)
    (u0 : i-1 ≤ u) (u1 : u ≤ i) (v0 : j-1 ≤ v) (v1 : v ≤ j) :
    World (wall k u) (wall k v) ∧ Together (wall k u) (wall k v) := by
  have r : (1:ℝ) ≤ k := by exact_mod_cast hk
  have pos : (0:ℝ)<2*k := by linarith
  have ux : (i:ℝ)-1 ≤ u := by exact_mod_cast u0
  have uy : (u:ℝ) ≤ i := by exact_mod_cast u1
  have vx : (j:ℝ)-1 ≤ v := by exact_mod_cast v0
  have vy : (v:ℝ) ≤ j := by exact_mod_cast v1
  obtain ⟨a,b,c,d⟩ := ok
  obtain ⟨ix,jx,iy,jy⟩ := cell
  have xl := mul_le_mul_of_nonneg_left a pos.le
  have xu := mul_le_mul_of_nonneg_left b pos.le
  have yl := mul_le_mul_of_nonneg_left c pos.le
  have yu := mul_le_mul_of_nonneg_left d pos.le
  have g0 : (838:ℝ)*(2*k)  ≤  2*u+1 := by linarith
  have g1 : 2*(u:ℝ)+1  ≤  852*(2*k) := by linarith
  have g2 : (-89:ℝ)*(2*k)  ≤  2*v+1 := by linarith
  have g3 : 2*(v:ℝ)+1  ≤  -84*(2*k) := by linarith
  have r0 : (-86620651:ℝ)*k - 1500000  ≤  1000000*v := by linarith
  have r1 : (1000000:ℝ)*v  ≤  -86168726*k+500000 := by linarith
  constructor
  · unfold World wall embed
    push_cast
    exact ⟨(le_div_iff₀ pos).mpr g0,(div_le_iff₀ pos).mpr g1,
      (le_div_iff₀ pos).mpr g2,(div_le_iff₀ pos).mpr g3⟩
  · apply lift_law u v k hk dig
    · exact ⟨by exact_mod_cast r0,by exact_mod_cast r1⟩
    · exact ⟨by exact_mod_cast g0,by exact_mod_cast g1,by exact_mod_cast g2,by exact_mod_cast g3⟩

theorem crossing_law (k i j : Int) (hk : 1 ≤ k) (dig : Digit k) (x y : ℝ)
    (ok : InRange x y) (trueFit : eval original x y=0) (cell : InCell k i j x y) :
    eval rival (wall k (i-1)) (wall k j) < 0 ∧
    0 < eval rival (wall k i) (wall k (j-1)) := by
  have pos : (0:ℝ)<2*k := by
    have : (1:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  obtain ⟨a,h⟩ := range_law x y k i j (i-1) j hk dig ok cell (by omega) (by omega) (by omega) (by omega)
  obtain ⟨b,g⟩ := range_law x y k i j i (j-1) hk dig ok cell (by omega) (by omega) (by omega) (by omega)
  obtain ⟨p,q,r,s⟩ := ok
  have here : World x y := by
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨ix,jx,iy,jy⟩ := cell
  have bounds (w : ℝ) (t : Int) (l : (2*t-1:ℝ)  ≤  2*k*w) (u : 2*k*w  ≤  (2*t+1:ℝ)) :
      wall k (t-1)  ≤  w ∧ w  ≤  wall k t := by
    unfold wall embed
    push_cast
    rw [div_le_iff₀ pos, le_div_iff₀ pos]
    constructor <;> linarith
  obtain ⟨a1,a2⟩ := bounds x i ix jx
  obtain ⟨b1,b2⟩ := bounds y j iy jy
  have low := ordered_law _ _ _ _ a here a1 b2
  have high := ordered_law _ _ _ _ here b a2 b1
  rcases h with h|h <;> rcases g with g|g <;> constructor <;> linarith

def moveX (k i : Int) (w : ℝ) := wall k (i-1) + w / k
def moveY (k j : Int) (w : ℝ) := wall k j - w / k

theorem path_law (k i j : Int) (hk : 1 ≤ k) (w : ℝ) (lo : 0<w) (hi : w<1) :
    Interior k i j (moveX k i w) (moveY k j w) := by
  have pos : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have hx : 2*k*moveX k i w = 2*(i:ℝ)-1+2*w := by
    unfold moveX wall embed
    push_cast;field_simp;ring
  have hy : 2*k*moveY k j w = 2*(j:ℝ)+1-2*w := by
    unfold moveY wall embed
    push_cast;field_simp
  unfold Interior
  rw [hx,hy]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem mimic_law (k i j : Int) (hk : 1 ≤ k) (dig : Digit k) (x y : ℝ)
    (ok : InRange x y) (trueFit : eval original x y=0) (cell : InCell k i j x y) :
    ∃ u v : ℝ, Interior k i j u v ∧ eval rival u v=0 := by
  have pos : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  obtain ⟨neg,gt⟩ := crossing_law k i j hk dig _ _ ok trueFit cell
  let g (w : ℝ) := eval rival (moveX k i w) (moveY k j w)
  have cont : Continuous g := by
    unfold g eval moveX moveY
    fun_prop
  have a : g 0 < 0 := by simpa [g,moveX,moveY] using neg
  have e : moveX k i 1 = wall k i := by
    unfold moveX wall embed
    push_cast;field_simp;ring
  have f : moveY k j 1 = wall k (j-1) := by
    unfold moveY wall embed
    push_cast;field_simp;ring
  have b : 0 < g 1 := by unfold g;rw [e,f];exact gt
  obtain ⟨w,⟨wl,wh⟩,hit⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num)
    cont.continuousOn (show (0:ℝ) ∈ Set.Icc (g 0) (g 1) from ⟨a.le,b.le⟩)
  have pl : 0<w := lt_of_le_of_ne wl (by intro he;rw [←he] at hit;linarith)
  have ph : w<1 := lt_of_le_of_ne wh (by intro he;rw [he] at hit;linarith)
  exact ⟨moveX k i w,moveY k j w,path_law _ _ _ hk w pl ph,hit⟩
end PairArcBox
