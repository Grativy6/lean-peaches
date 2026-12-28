import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/- Six real reports from a single homogeneous quadratic. No stochastic assumption. -/
noncomputable section
namespace Disk
set_option maxHeartbeats 1200000
structure P where
  x : ℝ
  y : ℝ
  z : ℝ
structure Q where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ
def val (q : Q) (p : P) :=
  q.a*p.x^2 + q.b*p.y^2 + q.c*p.z^2 + q.d*p.x*p.y + q.e*p.x*p.z + q.f*p.y*p.z
def A : P := ⟨9/2,0,0⟩
def B : P := ⟨9/4,9/4,0⟩
def C : P := ⟨18/5,0,9/5⟩
def D : P := ⟨2,2,1⟩
def E : P := ⟨4,1,-1⟩
def W : P := ⟨4,0,1⟩
def V : P := ⟨0,0,9⟩
def O : P := ⟨13/4,1,1/2⟩
def U : P := ⟨19/5,1/2,2/5⟩
def plane (p : P) := 2*p.x+2*p.y+p.z=9
def H (p : P) := 2*(p.x^2+p.y^2+p.z^2)-p.x*(2*p.x+2*p.y+p.z)
def inside (p : P) := plane p ∧ H p ≤ 0
def near (d x a : ℝ) := -d ≤ x-a ∧ x-a ≤ d
def guard (d : ℝ) (q : Q) :=
  near d (val q A) 0 ∧ near d (val q B) 0 ∧ near d (val q C) 0 ∧
  near d (val q D) 0 ∧ near d (val q E) 0
def Fits (p : P) (d w r : ℝ) :=
  ∃ read : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ, ∀ (q : Q) (a b c e f s : ℝ),
    near d (val q A) a → near d (val q B) b → near d (val q C) c →
    near d (val q D) e → near d (val q E) f → near w (val q p) s →
    near r (val q V) (read a b c e f s)

def minus (q : Q) : Q := ⟨-q.a,-q.b,-q.c,-q.d,-q.e,-q.f⟩
def adjust (q : Q) (k : ℝ) : Q :=
  ⟨q.a,q.b+2*k,q.c+2*k,q.d-2*k,q.e-k,q.f⟩
def blank : Q := ⟨0,0,0,0,0,0⟩
def unit : Q := ⟨4/81,4/81,1/81,8/81,4/81,4/81⟩
def plusQ : Q := ⟨4/81,188/405,493/405,-32/45,-224/405,68/81⟩
def minusQ : Q := ⟨-4/81,-52/405,493/405,-8/405,-16/45,52/81⟩
def edgeQ : Q := adjust unit (244/405)
def oldQ (d w : ℝ) : Q :=
  adjust ⟨4*d/81,4*d/81,d/81,8*d/81,4*d/81,4*d/81⟩ ((d+w)/2)

theorem opposite (q : Q) (p : P) : val (minus q) p = - val q p := by
  simp only [val,minus]
  ring

theorem update (q : Q) (p : P) (k : ℝ) : val (adjust q k) p = val q p + k*H p := by
  simp only [val,adjust,H]
  ring

theorem bound {p : P} {d w r : ℝ} (ok : Fits p d w r)
    (q : Q) (g : guard d q) (h : near w (val q p) 0) : val q V ≤ r := by
  have flip : ∀ (a : P) m, near m (val q a) 0 → near m (val (minus q) a) 0 := by
    intro a m u
    rw [opposite]
    unfold near at *
    constructor <;> linarith
  obtain ⟨read,test⟩ := ok
  obtain ⟨a,b,c,e,f⟩ := g
  have l := test q 0 0 0 0 0 0 a b c e f h
  have u := test (minus q) 0 0 0 0 0 0 (flip _ _ a) (flip _ _ b) (flip _ _ c)
    (flip _ _ e) (flip _ _ f) (flip _ _ h)
  rw [opposite] at u
  unfold near at l u
  linarith

theorem fixedGuard {d : ℝ} {q : Q} (g : guard d q) k : guard d (adjust q k) := by
  norm_num [guard,update,H,A,B,C,D,E] at g ⊢
  exact g

theorem original (q : Q) : val q V = 32*val q A+50*val q C-81*val q W := by
  simp only [val,A,C,W,V]
  ring

theorem originalPrice (d w r : ℝ) (h : 0 ≤ d) (j : 0 ≤ w) :
    Fits W d w r ↔ 82*d + 81*w ≤ r := by
  constructor
  · intro ok
    have g : guard d (oldQ d w) := by
      unfold oldQ
      apply fixedGuard
      simp only [guard,near,val,A,B,C,D,E]
      refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith
    have s : near w (val (oldQ d w) W) 0 := by
      simp only [near,oldQ,adjust,val,W]
      constructor <;> linarith
    have z := bound ok _ g s
    simp only [val,V,oldQ,adjust] at z
    linarith
  · intro h
    refine ⟨fun a _ c _ _ s => 32*a+50*c-81*s, ?_⟩
    intro q a b c e f s ha _ hc _ _ hs
    rw [original]
    unfold near at *
    constructor <;> linarith

theorem bestRead (q : Q) : val q V =
    -(64/5)*val q B + (33/2)*val q C + (27/2)*val q D + (99/5)*val q E - 36*val q U := by
  simp only [val,B,C,D,E,U,V]
  ring

theorem works : Fits U 1 1 (493/5) := by
  refine ⟨fun _ b c e f s => -(64/5)*b+(33/2)*c+(27/2)*e+(99/5)*f-36*s, ?_⟩
  intro q a b c e f s _ hb hc he hf hs
  rw [bestRead]
  unfold near at *
  constructor <;> linarith
end Disk
