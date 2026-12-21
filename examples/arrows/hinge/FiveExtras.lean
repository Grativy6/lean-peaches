import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

noncomputable section
namespace FiveExtras
abbrev Vec := ℝ × ℝ × ℝ
def norm (x : Vec) := x.1^2+x.2.1^2+x.2.2^2
def dot (x y : Vec) := x.1*y.1+x.2.1*y.2.1+x.2.2*y.2.2
def add (x y : Vec) : Vec := (x.1+y.1,x.2.1+y.2.1,x.2.2+y.2.2)
def diff (x y : Vec) : Vec := (x.1-y.1,x.2.1-y.2.1,x.2.2-y.2.2)
def dbl (x : Vec) := add x x
def row (q : ℝ) : Vec := (q,q,q)
def h : Vec := (1,1,-1)
def L (p : ℝ) := 1+p^2
def x (q : ℝ) := 3*(1+q)/8
def y (q : ℝ) := 3*(q-1)/4
def first (q r : ℝ) : Vec := (x q+r,x q-r,y q)
def spin (u v : Vec) : Vec := add u v
def cycle (x : Vec) : Vec := (x.2.1,x.2.2,x.1)
def face (p q : ℝ) := add (0,p^2,1) (row q)

theorem cyclic_norm (u : Vec) : norm (cycle u) = norm u := by
  simp only [norm,cycle]
  ring

theorem cyclic_dot (u v : Vec) : dot (cycle u) (cycle v) = dot u v := by
  simp only [dot,cycle]
  ring

theorem turn_eq (p s : ℝ) (hp : p^2+p=1) (hs : s^2=2)
    (q : ℝ) (hq : q=(s*p-L p)/3) :
    3*q^2+2*L p*q+p^2=0 := by
  rw [hq]
  unfold L
  linear_combination (p^2/3) * hs - ((p^2-p-1)/3) * hp

theorem face_norm (p q : ℝ) (hp : p^2+p=1) (hq : 3*q^2+2*L p*q+p^2=0) :
    norm (face p q) = 2*p^2 := by
  simp only [norm,face,add,row]
  unfold L at hq
  linear_combination hq + (p^2-p-1) * hp

theorem face_right (p q : ℝ) (hq : 3*q^2+2*L p*q+p^2=0) :
    dot (face p q) (cycle (face p q)) = 0 := by
  simp only [dot,face,cycle,add,row]
  unfold L at hq
  linear_combination hq

theorem face_side (p q : ℝ) (hp : p^2+p=1) (hq : 3*q^2+2*L p*q+p^2=0) :
    norm (diff (face p q) (cycle (face p q))) = (2*p)^2 := by
  have a := face_norm p q hp hq
  have b := face_right p q hq
  have c := cyclic_norm (face p q)
  simp only [norm,diff,dot] at a b c ⊢
  linarith

theorem three_lengths (p q r : ℝ) (hr : 2*r^2=L p-2*(x q)^2-(y q)^2) :
    norm (first q r) = L p ∧ norm (diff h (first q r)) = L p ∧
    norm (diff (row q) (first q r)) = L p := by
  simp only [norm,diff,h,first,row,x,y] at hr ⊢
  constructor
  · linear_combination hr
  constructor <;> linear_combination hr

theorem remaining (p q r : ℝ) (hr : 2*r^2=L p-2*(x q)^2-(y q)^2) :
    norm (diff (first q r) (add h (row q))) = L p + 2*q := by
  simp only [norm,diff,first,add,h,row,x,y] at hr ⊢
  linear_combination hr

theorem pair_lengths (u v : Vec) (l : ℝ)
    (hperp : dot u v=0) (hv : norm v=l-norm u) :
    norm (add u v) = l ∧ norm (diff u v) = l := by
  simp only [norm,add,diff,dot] at hperp hv ⊢
  constructor <;> linarith

theorem shifts (u v : Vec) (q : ℝ) (a : Vec)
    (hw : dbl u = diff a (add h (row q))) :
    let b := diff h a
    let c := diff (row q) a
    let d := spin u v
    let e := diff u v
    add a b = h ∧ add c (add d e) = diff (0,0,0) h ∧
    add a c = row q ∧ add b (add d e) = diff (0,0,0) (row q) := by
  have eq : add (spin u v) (diff u v) = dbl u := by
    simp [spin,add,diff,dbl]
  dsimp only
  rw [eq,hw]
  simp [add,diff]

theorem sphere_line (u v : Vec) (target : ℝ) :
    norm (add u v) = target ↔ 2 * dot u v = target - norm u - norm v := by
  simp only [norm,add,dot]
  constructor <;> intro h₁ <;> linarith

theorem circle_obstruction (u v t : Vec) (g j : ℝ)
    (hu : 2*dot t u = -g) (hv : 2*dot t v = -j)
    (plane : norm t*(norm u*norm v-(dot u v)^2) =
      (dot t u)^2*norm v+(dot t v)^2*norm u-2*dot t u*dot t v*dot u v) :
    4*norm t*(norm u*norm v-(dot u v)^2)=
       g^2*norm v+j^2*norm u-2*g*j*dot u v := by
  have a : g= -2*dot t u := by linarith
  have b : j= -2*dot t v := by linarith
  rw [a,b]
  linear_combination 4 * plane

end FiveExtras
