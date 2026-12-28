import SixSamples
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
noncomputable section
namespace Exchange
open SixSamples SixSamples.Poly
abbrev Point := Pt ℝ
abbrev Curve := Poly ℝ
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000



def Vanishes (q : Curve) := xx q=0 ∧ xy q=0 ∧ yy q=0 ∧ lx q=0 ∧ ly q=0 ∧ cc q=0
def Values (q : Curve) (p r s t u v : Point) (a b c d e f : ℝ) :=
  atP q p=a ∧ atP q r=b ∧ atP q s=c ∧ atP q t=d ∧ atP q u=e ∧ atP q v=f
def Full (p r s t u v : Point) :=
  ∀ a b c d e f : ℝ, ∃ q : Curve, Values q p r s t u v a b c d e f
def Unique (p r s t u v : Point) :=
  ∀ q : Curve, Values q p r s t u v 0 0 0 0 0 0 → Vanishes q
def Basis (p r s t u v : Point) := Full p r s t u v ∧ Unique p r s t u v
def Sample (p : Point) (h : ℝ) (z : Point) :=
  z=p ∨ z=xp p h ∨ z=xm p h ∨ z=yp p h ∨ z=ym p h ∨ z=diag p h

theorem zero_law (q : Curve) (h : Vanishes q) (p : Point) : atP q p = 0 := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  unfold atP
  rw [a,b,c,d,e,f];ring

theorem stencil_law (p : Point) (h : ℝ) (pos : 0<h) :
    Unique p (xp p h) (xm p h) (yp p h) (ym p h) (diag p h) := by
  intro q w
  obtain ⟨a,b,c,d,e,f⟩ := w
  have g : two = (2:ℝ) := by unfold two;ring
  have u := xx_law q p h
  have v := xy_law q p h
  have k := yy_law q p h
  have l := lx_law q p h
  have m := ly_law q p h
  rw [a,b,c,g] at u
  rw [a,b,d,f] at v
  rw [a,d,e,g] at k
  rw [b,c,g] at l
  rw [d,e,g] at m
  have a0 : xx q = 0 := (mul_eq_zero.mp (show 2*h*h*xx q=0 by linarith)).resolve_left (by positivity)
  have b0 : xy q = 0 := (mul_eq_zero.mp (show h*h*xy q=0 by linarith)).resolve_left (by positivity)
  have c0 : yy q = 0 := (mul_eq_zero.mp (show 2*h*h*yy q=0 by linarith)).resolve_left (by positivity)
  have d0 : ax q p = 0 := (mul_eq_zero.mp (show 2*h*ax q p=0 by linarith)).resolve_left (by positivity)
  have e0 : ay q p = 0 := (mul_eq_zero.mp (show 2*h*ay q p=0 by linarith)).resolve_left (by positivity)
  simp only [ax,ay,a0,b0,c0,mul_zero,zero_mul,zero_add] at d0 e0
  simp only [atP,a0,b0,c0,d0,e0,zero_mul,zero_add] at a
  exact ⟨a0,b0,c0,d0,e0,a⟩

theorem detect_law (p : Point) (h : ℝ) (pos : 0<h) (q : Curve) (nz : ¬Vanishes q) :
    ∃ z : Point, Sample p h z ∧ atP q z≠0 := by
  by_contra fail
  have every (z : Point) (s : Sample p h z) : atP q z=0 :=
    Classical.byContradiction (fun ne => fail ⟨z,s,ne⟩)
  apply nz
  apply stencil_law p h pos q
  unfold Values
  exact ⟨every p (.inl rfl),every _ (by unfold Sample;right;left;rfl),
    every _ (by unfold Sample;right;right;left;rfl),
    every _ (by unfold Sample;right;right;right;left;rfl),
    every _ (by unfold Sample;right;right;right;right;left;rfl),
    every _ (by unfold Sample;right;right;right;right;right;rfl)⟩

theorem initial_law : Basis (0,0) (1,0) (-1,0) (0,1) (0,-1) (1,1) := by
  constructor
  · intro a b c d e f
    refine ⟨poly ((b+c-2*a)/2) (f-b-d+a) ((d+e-2*a)/2) ((b-c)/2) ((d-e)/2) a,?_⟩
    simp only [Values,atP,poly,x,y]
    exact ⟨by ring,by ring,by ring,by ring,by ring,by ring⟩
  · have h := stencil_law (0,0) 1 (by norm_num)
    simpa [xp,xm,yp,ym,diag,pt,x,y] using h

theorem rotate_law (p r s t u v : Point) (h : Basis p r s t u v) : Basis r s t u v p := by
  constructor
  · intro a b c d e f
    obtain ⟨q,x1,x2,x3,x4,x5,x6⟩ := h.1 f a b c d e
    exact ⟨q,x2,x3,x4,x5,x6,x1⟩
  · rintro q ⟨x1,x2,x3,x4,x5,x6⟩
    exact h.2 q ⟨x6,x1,x2,x3,x4,x5⟩

theorem substitute_law (p r s t u v z : Point) (h : Basis p r s t u v)
    (w : Curve) (row : Values w p r s t u v 1 0 0 0 0 0) (safe : atP w z ≠ 0) :
    Basis z r s t u v := by
  obtain ⟨a1,a2,a3,a4,a5,a6⟩ := row
  constructor
  · intro a b c d e f
    obtain ⟨q,_,b2,b3,b4,b5,b6⟩ := h.1 0 b c d e f
    refine ⟨update q w ((a-atP q z)/atP w z),?_⟩
    simp [Values,update_law,a2,a3,a4,a5,a6,b2,b3,b4,b5,b6,div_mul_cancel₀ _ safe]
  · intro q values
    obtain ⟨b1,b2,b3,b4,b5,b6⟩ := values
    have zero : Vanishes (update q w (-(atP q p))) := by
      apply h.2
      simp [Values,update_law,a1,a2,a3,a4,a5,a6,b2,b3,b4,b5,b6]
    have eq := zero_law _ zero z
    rw [update_law,b1,zero_add] at eq
    have p0 := neg_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right safe)
    exact h.2 q ⟨p0,b2,b3,b4,b5,b6⟩

theorem exchange_law {p r s t u v : Point} (h : Basis p r s t u v)
    (where0 : Point) (step : ℝ) (pos : 0<step) :
    ∃ z : Point, Sample where0 step z ∧ Basis r s t u v z := by
  obtain ⟨w,row⟩ := h.1 1 0 0 0 0 0
  have nz : ¬Vanishes w := by
    intro e
    have a := zero_law _ e p
    have b := row.1
    linarith
  obtain ⟨z,c,d⟩ := detect_law _ _ pos w nz
  exact ⟨z,c,rotate_law _ _ _ _ _ _ (substitute_law _ _ _ _ _ _ _ h w row d)⟩
end Exchange
