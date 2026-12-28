import FineGrid
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
noncomputable section
namespace CommonCell
open Lattice FineGrid
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000
abbrev K := ℝ
def embed (u : Int) : K := (u : K)

def eval (c : Curve) (x y : K) :=
  (embed (aa c)*x+embed (bb c)*y+embed (dd c))*x +
    (embed (cc c)*y+embed (ee c))*y + embed (ff c)

def wall (i : Num) :=
  embed i / 2000000

def disc (c : Curve) :=
  bb c * bb c - 4 * aa c * cc c

def det (c : Curve) :=
  4*aa c*cc c*ff c + bb c*dd c*ee c - aa c*ee c*ee c - cc c*dd c*dd c - bb c*bb c*ff c

def glide (l h : Num) (r : K) :=
  (1-r)*wall l + r*wall h

def InRange (x y : ℝ) :=
  844  ≤  x ∧ x  ≤  846 ∧ -86620651  ≤  1000000*y ∧ 1000000*y  ≤  -86168726

def World (x y : ℝ) := 838 ≤ x ∧ x ≤ 852 ∧ -89 ≤ y ∧ y ≤ -84

def Together (x y : ℝ) :=
    (eval original x y<0 ∧ eval rival x y<0) ∨ (0<eval original x y ∧ 0<eval rival x y)

theorem shapes_law : 0 < disc original ∧ disc rival < 0 ∧ det original ≠ 0 ∧ det rival ≠ 0 := by
  decide

theorem vertex_law (c : Curve) (i j : Int) :
    (value c i j scale:ℝ) = (2000000:ℝ)^2 * eval c (wall i) (wall j) := by
  unfold value eval wall embed scale
  push_cast;ring

theorem lift_law (i j : Int)
    (r : -173241303 ≤ j ∧ j ≤ -172337451) (g : onGrid scale i j) : Together (wall i) (wall j) := by
  have m : 0<(2000000:ℝ)^2 := by positivity
  rcases aligned_law i j r g with ⟨a,b⟩|⟨a,b⟩
  · left
    have c := Int.cast_lt (R:=ℝ) |>.mpr a
    have d := Int.cast_lt (R:=ℝ) |>.mpr b
    rw [vertex_law,Int.cast_zero] at c d
    exact ⟨neg_of_mul_neg_right c m.le,neg_of_mul_neg_right d m.le⟩
  · right
    have c := Int.cast_pos (R:=ℝ) |>.mpr a
    have d := Int.cast_pos (R:=ℝ) |>.mpr b
    rw [vertex_law] at c d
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


def Span (l h : Int) (x : K) :=
  (l=h ∧ x=wall l) ∨ (h=l+1 ∧ wall l<x ∧ x<wall h)

def Same (x y : K) := ∀ j : Int, (x ≤ wall j ↔ y ≤ wall j) ∧ (wall j ≤ x ↔ wall j ≤ y)

theorem wall_law (a b : Int) (h : a ≤ b) : wall a ≤ wall b := by
  unfold wall embed
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)

theorem span_law (x : K) : ∃ l h : Int, Span l h x := by
  let l := ⌊2000000*x⌋
  have lo : (l:ℝ) ≤ 2000000*x := Int.floor_le _
  have hi : 2000000*x < (l:ℝ)+1 := Int.lt_floor_add_one _
  by_cases v : x=wall l
  · exact ⟨l,l,.inl ⟨rfl,v⟩⟩
  · have left : wall l ≤ x := by unfold wall embed;linarith
    have right : x < wall (l+1) := by unfold wall embed;push_cast;linarith
    exact ⟨l,l+1,.inr ⟨rfl,lt_of_le_of_ne left (Ne.symm v),right⟩⟩

theorem same_law (l h : Int) (x y : K) (sx : Span l h x) (sy : Span l h y) : Same x y := by
  intro j
  rcases sx with ⟨a,b⟩|⟨a,b,c⟩ <;> rcases sy with ⟨p,q⟩|⟨p,q,r⟩
  · rw [b,q];simp
  · omega
  · omega
  · by_cases k : j ≤ l
    · have v := wall_law _ _ k
      constructor <;> constructor <;> intro <;> linarith
    · have v := wall_law h j (by omega)
      constructor <;> constructor <;> intro <;> linarith

theorem glide_law (l h : Int) (x t : K) (s : Span l h x) (a : 0<t) (b : t<1) :
    Span l h (glide l h t) := by
  rcases s with ⟨e,_⟩|⟨e,u,v⟩
  · exact .inl ⟨e,by rw [glide,e];ring⟩
  · have gap : 0<wall h-wall l := by linarith
    have p := mul_pos a gap
    have q := mul_pos (show 0<1-t by linarith) gap
    unfold glide
    exact .inr ⟨e,by linarith,by linarith⟩

theorem contained_law (l h : Int) (x : K) (s : Span l h x) :
    wall l ≤ x ∧ x ≤ wall h ∧ x-wall l ≤ 1/2000000 ∧ wall h-x ≤ 1/2000000 := by
  rcases s with ⟨e,rfl⟩|⟨rfl,p,q⟩
  · rw [e];simp
  · have step : wall (l+1)-wall l = 1/2000000 := by unfold wall embed;push_cast;ring
    exact ⟨p.le,q.le,by linarith,by linarith⟩

theorem range_law (x y : K) (i j : Int)
    (ok : InRange x y)
    (a : x-wall i ≤ 1/2000000) (b : wall i-x ≤ 1/2000000)
    (c : y-wall j ≤ 1/2000000) (d : wall j-y ≤ 1/2000000) :
    World (wall i) (wall j) ∧ Together (wall i) (wall j) := by
  obtain ⟨x1,x2,y1,y2⟩ := ok
  have good : World (wall i) (wall j) := by
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  refine ⟨good,lift_law _ _ ?_ ?_⟩
  · unfold wall embed at c d
    have r : (-173241303:ℝ) ≤ j := by linarith
    have s : (j:ℝ) ≤ -172337451 := by linarith
    exact ⟨by exact_mod_cast r,by exact_mod_cast s⟩
  · unfold wall embed at a b c d
    have x0 : (838:ℝ)*2000000 ≤ i := by linarith
    have u0 : (i:ℝ) ≤ 852*2000000 := by linarith
    have y0 : (-89:ℝ)*2000000 ≤ j := by linarith
    have v0 : (j:ℝ) ≤ -84*2000000 := by linarith
    unfold onGrid scale
    exact ⟨by exact_mod_cast x0,by exact_mod_cast u0,by exact_mod_cast y0,by exact_mod_cast v0⟩

theorem crossing_law (x y : K) (l h i j : Int)
    (ok : InRange x y) (eq : eval original x y=0) (sx : Span l h x) (sy : Span i j y) :
    eval rival (wall l) (wall j) < 0 ∧ 0 < eval rival (wall h) (wall i) := by
  obtain ⟨x1,x2,x3,x4⟩ := contained_law l h x sx
  obtain ⟨y1,y2,y3,y4⟩ := contained_law i j y sy
  obtain ⟨a,s⟩ := range_law x y l j ok x3 (by linarith) (by linarith) y4
  obtain ⟨b,t⟩ := range_law x y h i ok (by linarith) x4 y3 (by linarith)
  obtain ⟨p,q,r,w⟩ := ok
  have here : World x y := ⟨by linarith,by linarith,by linarith,by linarith⟩
  have left := ordered_law _ _ _ _ a here x1 y2
  have right := ordered_law _ _ _ _ here b x2 y1
  rcases s with s|s <;> rcases t with t|t <;> constructor <;> linarith

theorem mimic_law (x y : K) (ok : InRange x y) (eq : eval original x y=0) :
    ∃ u v : K, eval rival u v=0 ∧ Same x u ∧ Same y v := by
  obtain ⟨l,h,s⟩ := span_law x
  obtain ⟨i,j,t⟩ := span_law y
  obtain ⟨neg,gt⟩ := crossing_law x y l h i j ok eq s t
  let g (z : K) := eval rival (glide l h z) (glide i j (1-z))
  have cont : Continuous g := by
    unfold g eval glide
    fun_prop
  have a : g 0 < 0 := by simpa [g,glide] using neg
  have b : 0 < g 1 := by simpa [g,glide] using gt
  obtain ⟨z,⟨lo,hi⟩,hit⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num)
    cont.continuousOn (show (0:ℝ) ∈ Set.Icc (g 0) (g 1) from ⟨a.le,b.le⟩)
  have p : 0<z := lt_of_le_of_ne lo (by intro ke;rw [←ke] at hit;linarith)
  have q : z<1 := lt_of_le_of_ne hi (by intro ke;rw [ke] at hit;linarith)
  exact ⟨glide l h z,glide i j (1-z),hit,same_law _ _ _ _ s (glide_law _ _ _ _ s p q),
    same_law _ _ _ _ t (glide_law _ _ _ _ t (by linarith) (by linarith))⟩
end CommonCell
