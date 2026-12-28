import OldSamePoint
import Mathlib.Analysis.Real.Sqrt
noncomputable section
namespace OldMotionArc
open OldLens OldCommonCell OldLattice OldSamePoint
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

def positiveDen (t : K) :=
  (denom t + 1 + abs (denom t - 1))/2

def trueX (t : K) :=
  numerX t / positiveDen t

def trueY (t : K) :=
  numerY t / positiveDen t

def aval (x : K) :=
  embed (bb rival)*x + embed (ee rival)

def bval (x : K) :=
  (embed (aa rival)*x+embed (dd rival))*x + embed (ff rival)

def rad (x : K) :=
  aval x * aval x - 4*embed (cc rival)*bval x

def xSlope (x u y : K) :=
  embed (aa rival)*(x+u) + embed (bb rival)*y + embed (dd rival)

def ySlope (x y v : K) :=
  embed (bb rival)*x + embed (cc rival)*(y+v) + embed (ee rival)

def height (x : K) := (-aval x - Real.sqrt (abs (rad x))) / (2*embed (cc rival))

def On (x y : K) := World x y ∧ OldCommonCell.eval rival x y = 0

def MatchAt (view : Plan) (r x y : K) :=
  On x y ∧ Same view (posX r) x ∧ Same view (posY r) y

theorem source_law (r : K) (a : 0 ≤ r) (b : r ≤ 1) : trueX r = posX r ∧ trueY r = posY r := by
  have u : 0 ≤ denom r-1 := by unfold denom;nlinarith
  have eq : positiveDen r = denom r := by unfold positiveDen;rw [abs_of_nonneg u];ring
  unfold trueX trueY posX posY
  rw [eq];exact ⟨rfl,rfl⟩

theorem continuous_law : Continuous trueX ∧ Continuous trueY ∧ Continuous height := by
  have pos : ∀ t, positiveDen t ≠ 0 := by
    intro t
    unfold positiveDen
    linarith [neg_le_abs (denom t-1)]
  have cd : Continuous positiveDen := by unfold positiveDen denom;fun_prop
  have cx : Continuous numerX := by unfold numerX;fun_prop
  have cy : Continuous numerY := by unfold numerY;fun_prop
  refine ⟨cx.div cd pos,cy.div cd pos,?_⟩
  unfold height rad aval bval
  fun_prop

theorem progress_law (a b : K) (lo : 0 ≤ a) (ab : a < b) (hi : b ≤ 1) :
    posX a < posX b ∧ posY a < posY b := by
  have ia := positive_law a lo (by linarith)
  have ib := positive_law b (by linarith) hi
  have p := mul_nonneg lo (show 0 ≤ b by linarith)
  have dx : numerX b * denom a - numerX a * denom b =
      (b-a)*(1935867249439332575103360+1396028927281660825440*(b+a)+790347494397019608*b*a) :=
    by unfold numerX denom;ring
  have dy : numerY b * denom a - numerY a * denom b =
      (b-a)*(792678767355602496974976-271371001489631836128*(b+a)+718412002115353224*b*a) :=
    by unfold numerY denom;ring
  have px := mul_pos (show 0<b-a by linarith) (show
      0<1935867249439332575103360+1396028927281660825440*(b+a)+790347494397019608*b*a by linarith)
  have py := mul_pos (show 0<b-a by linarith) (show
      0<792678767355602496974976-271371001489631836128*(b+a)+718412002115353224*b*a by linarith)
  unfold posX posY
  rw [div_lt_div_iff₀ ia ib,div_lt_div_iff₀ ia ib]
  constructor <;> linarith

theorem point_law {view : Plan} (ok : Clean view) (r : K) (lo : 0 ≤ r) (hi : r ≤ 1) : ∃ x y : K, MatchAt view r x y := by
  obtain ⟨x,y,hit,s,t⟩ := shared_law ok r lo hi
  obtain ⟨a,b,c,d⟩ := interior_law r lo hi
  have x1 := ((s 1676000000 (by right;unfold Nail;omega)).2).mp
  have x2 := ((s 1704000000 (by right;unfold Nail;omega)).1).mp
  have y1 := ((t (-178000000) (by right;unfold Nail;omega)).2).mp
  have y2 := ((t (-168000000) (by right;unfold Nail;omega)).1).mp
  norm_num [wall,embed] at x1 x2 y1 y2
  exact ⟨x,y,⟨⟨x1 (by linarith),x2 (by linarith),y1 (by linarith),y2 (by linarith)⟩,hit⟩,s,t⟩

theorem slopes_law (x y u v : K) (p : World x y) (q : World u v) :
    0 < xSlope x u v ∧ ySlope x y v < 0 := by
  obtain ⟨x0,x1,y0,y1⟩ := p
  obtain ⟨u0,u1,v0,v1⟩ := q
  norm_num [xSlope,ySlope,embed,rival,conic,aa,bb,cc,dd,ee]
  constructor <;> linarith

theorem difference_law (x y u v : K) :
    OldCommonCell.eval rival u v - OldCommonCell.eval rival x y =
      (u-x)*xSlope x u v + (v-y)*ySlope x y v := by
  unfold OldCommonCell.eval xSlope ySlope;ring

theorem increasing_law {x y u v : K} (p : On x y) (q : On u v) : x<u ↔ y<v := by
  obtain ⟨a,b⟩ := slopes_law _ _ _ _ p.1 q.1
  have e := difference_law x y u v
  rw [q.2,p.2] at e
  constructor
  · intro h
    by_contra w
    have s := mul_pos (show 0<u-x by linarith) a
    have t := mul_nonneg_of_nonpos_of_nonpos (show v-y ≤ 0 by linarith) b.le
    linarith
  · intro h
    by_contra w
    have s := mul_nonpos_of_nonpos_of_nonneg (show u-x ≤ 0 by linarith) a.le
    have t := mul_neg_of_pos_of_neg (show 0<v-y by linarith) b
    linarith

theorem height_law (x y : K) (p : On x y) : height x = y := by
  have h := (slopes_law _ _ _ _ p.1 p.1).2
  have eq := p.2
  let c := embed (cc rival)
  have neg : 2*c*y + aval x < 0 := by unfold aval c; unfold ySlope at h; linarith
  have ne : 2*c≠0 := by norm_num [c,embed,rival,cc,conic]
  have z : c*y*y + aval x*y + bval x = 0 := by
    unfold c aval bval
    unfold OldCommonCell.eval at eq
    linarith
  have k : rad x = (-(2*c*y+aval x))^2 := by
    unfold rad
    change aval x*aval x-4*c*bval x = _
    have m := congrArg (fun t : K => c*t) z
    linarith only [m]
  unfold height
  rw [k,abs_of_nonneg (sq_nonneg _),Real.sqrt_sq (by linarith)]
  apply (div_eq_iff ne).mpr
  ring

theorem between_law (x y u v z : K) (p : On x y) (q : On u v) (a : x<z) (b : z<u) :
    On z (height z) ∧ y < height z ∧ height z < v := by
  have yv := (increasing_law p q).mp (by linarith)
  obtain ⟨x0,x1,y0,y1⟩ := p.1
  obtain ⟨u0,u1,v0,v1⟩ := q.1
  have wy : World z y := ⟨by linarith,by linarith,y0,y1⟩
  have wv : World z v := ⟨by linarith,by linarith,v0,v1⟩
  have g : 0<OldCommonCell.eval rival z y := by
    have l := mul_pos (show 0<z-x by linarith) (slopes_law _ _ _ _ p.1 wy).1
    have f := difference_law x y z y
    rw [p.2] at f;linarith
  have h : OldCommonCell.eval rival z v<0 := by
    have l := mul_pos (show 0<u-z by linarith) (slopes_law _ _ _ _ wv q.1).1
    have f := difference_law z v u v
    rw [q.2] at f;linarith
  have cont : Continuous (OldCommonCell.eval rival z) := by unfold OldCommonCell.eval;fun_prop
  obtain ⟨j,⟨lo,hi⟩,f⟩ := intermediate_value_Icc' yv.le cont.continuousOn
    (show (0:K) ∈ Set.Icc (OldCommonCell.eval rival z v) (OldCommonCell.eval rival z y) from ⟨h.le,g.le⟩)
  have m : On z j := ⟨⟨by linarith,by linarith,by linarith,by linarith⟩,f⟩
  rw [height_law z j m]
  exact ⟨m,(increasing_law p m).mp a,(increasing_law m q).mp b⟩
end OldMotionArc
