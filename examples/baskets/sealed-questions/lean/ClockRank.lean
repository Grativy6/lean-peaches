import ClockAlgebra
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
noncomputable section
namespace ClockRank
open ClockAlgebra
abbrev K := ℝ
abbrev Q := Quad ℝ
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def numX : Q :=
  mkQ 1117906717836720 938082390840 220085019

def numY : Q :=
  mkQ (-114726784278288) 652213807728 (-119305347)

def base : Q :=
  mkQ 1324473818080 (-620267928) (-988036)

def cross (p q d : Q) (t : K) :=
  val p t*val base t - val q t*val d t

def ratio (p d : Q) (t : K) :=
  val p t / val d t

def Three (f : K → K) := ∃ a b c : K, a<b ∧ b<c ∧ f a=0 ∧ f b=0 ∧ f c=0
def Five (f : K → K) :=
  ∃ a b c d e : K, a<b ∧ b<c ∧ c<d ∧ d<e ∧ f a=0 ∧ f b=0 ∧ f c=0 ∧ f d=0 ∧ f e=0

def Identical (p q d : Q) :=
  ∀ t : K, qa base*val p t=qa d*val numX t ∧ qa base*val q t=qa d*val numY t ∧
    qa base*val d t=qa d*val base t

private theorem strip (x y z : K) (u : x<y) (h : (y-x)*z=0) : z=0 :=
  (mul_eq_zero.mp h).resolve_left (by linarith)

theorem linear_law (a b u v : K) (uv : u<v)
    (x : p1 a b u=0) (y : p1 a b v=0) : a=0 ∧ b=0 := by
  have h := first_law a b u v
  rw [x,y,sub_zero] at h
  have k := strip _ _ _ uv h.symm
  unfold p1 at x
  exact ⟨by rw [k] at x;linarith,k⟩

theorem quadratic_law (a b c u v w : K) (uv : u<v) (vw : v<w)
    (x : p2 a b c u=0) (y : p2 a b c v=0) (z : p2 a b c w=0) :
    a=0 ∧ b=0 ∧ c=0 := by
  have step (t : K) (s : u<t) (h : p2 a b c t=0) : p1 (p1 b c u) c t=0 := by
    apply strip _ _ _ s
    rw [←second_law,h,x,sub_zero]
  obtain ⟨g,f⟩ := linear_law _ _ _ _ vw (step v uv y) (step w (by linarith) z)
  unfold p2 at x
  rw [g] at x
  unfold p1 at g;rw [f] at g
  exact ⟨by linarith,by linarith,f⟩

theorem cubic_law (a b c d u v w x : K) (uv : u<v) (vw : v<w) (wx : w<x)
    (p : p3 a b c d u=0) (q : p3 a b c d v=0) (r : p3 a b c d w=0) (s : p3 a b c d x=0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  have step (t : K) (m : u<t) (h : p3 a b c d t=0) :
      p2 (p2 b c d u) (p1 c d u) d t=0 := by
    apply strip _ _ _ m
    rw [←third_law,h,p,sub_zero]
  obtain ⟨f,g,j⟩ := quadratic_law _ _ _ _ _ _ vw wx (step v uv q)
    (step w (by linarith) r) (step x (by linarith) s)
  unfold p3 at p;rw [f] at p
  unfold p2 at f;rw [g] at f
  unfold p1 at g;rw [j] at g
  exact ⟨by linarith,by linarith,by linarith,j⟩

theorem quartic_law (a b c d e : K) (z : Five (p4 a b c d e)) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 := by
  obtain ⟨u,v,w,x,y,uv,vw,wx,xy,h1,h2,h3,h4,h5⟩ := z
  have step (t : K) (m : u<t) (h : p4 a b c d e t=0) :
      p3 (p3 b c d e u) (p2 c d e u) (p1 d e u) e t=0 := by
    apply strip _ _ _ m
    rw [←fourth_law,h,h1,sub_zero]
  obtain ⟨f,g,j,k⟩ := cubic_law _ _ _ _ _ _ _ _ vw wx xy (step v uv h2)
    (step w (by linarith) h3) (step x (by linarith) h4) (step y (by linarith) h5)
  unfold p4 at h1;rw [f] at h1
  unfold p3 at f;rw [g] at f
  unfold p2 at g;rw [j] at g
  unfold p1 at j;rw [k] at j
  exact ⟨by linarith,by linarith,by linarith,by linarith,k⟩

theorem joint_law (p d : Q) (knots : Five (cross p numX d)) :
    (∀ t : K, qa base*val p t=qa d*val numX t) ∧
    (∀ t : K, qa base*val d t=qa d*val base t) := by
  unfold cross at knots
  simp only [products_law] at knots
  obtain ⟨a,b,c,f,g⟩ := quartic_law _ _ _ _ _ knots
  simp only [m0,m1,m2,m3,m4,base,numX,mkQ,qa,qb,qc] at a b c f g
  have r : (1324473818080:K)*p.1=d.1*1117906717836720 := by linarith
  have s : (1324473818080:K)*p.2.1=d.1*938082390840 := by linarith
  have u : (1324473818080:K)*p.2.2=d.1*220085019 := by linarith
  have v : (1324473818080:K)*d.2.1=d.1*(-620267928) := by linarith
  have w : (1324473818080:K)*d.2.2=d.1*(-988036) := by linarith
  constructor <;> intro t <;> simp only [val,base,numX,mkQ,qa,qb,qc]
  · linarith only [r,congrArg (fun z : K => z*t) s,congrArg (fun z : K => z*t*t) u]
  · linarith only [congrArg (fun z : K => z*t) v,congrArg (fun z : K => z*t*t) w]

def Legal (d : Q) := ∀ t : K, 0 ≤ t → t ≤ 1 → 0<val d t

theorem base_law : Legal base := by
  intro t a b
  norm_num [base,val,mkQ,qa,qb,qc]
  nlinarith

theorem constant_law (d : Q) (p : Legal d) : 0<qa d := by
  have z := p 0 le_rfl (by norm_num)
  simpa [val] using z

theorem recover_law (p q d : Q) (hx : Five (cross p numX d))
    (hy : Three (fun t => qa base*val q t - qa d*val numY t)) : Identical p q d := by
  obtain ⟨x,den⟩ := joint_law _ _ hx
  let r := mix (qa base) (qa d) q numY
  have eq (t : K) : p2 (qa r) (qb r) (qc r) t = qa base*val q t - qa d*val numY t := by
    rw [←mix_law];change _=val r t
    unfold p2 p1 val;ring
  obtain ⟨u,v,w,uv,vw,h1,h2,h3⟩ := hy
  obtain ⟨a,b,c⟩ := quadratic_law (qa r) (qb r) (qc r) _ _ _ uv vw
    ((eq u).trans h1) ((eq v).trans h2) ((eq w).trans h3)
  intro t
  refine ⟨x t,?_,den t⟩
  apply sub_eq_zero.mp
  rw [←eq,a,b,c]
  unfold p2 p1;ring

theorem motion_law (p q d : Q) (h : Legal d) (same : Identical p q d)
    (t : K) (lo : 0 ≤ t) (hi : t ≤ 1) :
    ratio p d t=ratio numX base t ∧ ratio q d t=ratio numY base t := by
  obtain ⟨x,y,z⟩ := same t
  have normal (a b : Q) (m : qa base*val a t=qa d*val b t) :
      ratio a d t=ratio b base t := by
    unfold ratio
    rw [div_eq_div_iff (h t lo hi).ne' (base_law t lo hi).ne']
    apply mul_left_cancel₀ (constant_law _ base_law).ne'
    calc
      _ = (qa base*val a t)*val base t := by ring
      _ = val b t*(qa base*val d t) := by rw [m,z];ring
      _ = _ := by ring
  exact ⟨normal _ _ x,normal _ _ y⟩
end ClockRank
