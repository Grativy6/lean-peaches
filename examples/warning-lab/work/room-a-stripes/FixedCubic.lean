import FixedSource
import SevenWalk

/- Through weight three in l, one fixed pair of coordinates is enough:
   z = Z*l*x, N = S*l*x+W*l². The error is an integer multiple of l⁴. -/
noncomputable section
namespace Stripes.Fixed
open Seven

structure Cubic where
  const : ℤ
  linear : ℤ
  a : ℤ
  b : ℤ
  g : ℤ
  k : ℤ

namespace Cubic

def val (p : Cubic) (l x : ℤ) :=
  p.const+p.linear*l*x+l^2*(p.a+p.b*x^2)+l^3*x*(p.g+p.k*x^2)

def plus (p q : Cubic) : Cubic :=
  ⟨p.const+q.const,p.linear+q.linear,p.a+q.a,p.b+q.b,p.g+q.g,p.k+q.k⟩

def times (c d w : ℤ) (p : Cubic) : Cubic :=
  ⟨c*p.const,c*p.linear+d*p.const,c*p.a+w*p.const,c*p.b+d*p.linear,
    c*p.g+d*p.a+w*p.linear,c*p.k+d*p.b⟩

def readsAt (p : Cubic) (l x : ℤ) (v : ℚ) : Prop :=
  ∃ r : ℤ, v=(p.val l x:ℚ)+(l:ℚ)^4*r

variable {p q : Cubic} {l x : ℤ} {u v : ℚ}

theorem add_read (hp : p.readsAt l x u) (hq : q.readsAt l x v) :
    (p.plus q).readsAt l x (u+v) := by
  obtain ⟨r,rfl⟩ := hp
  obtain ⟨s,rfl⟩ := hq
  refine ⟨r+s,?_⟩
  simp only [val,plus]
  push_cast
  ring

theorem scale_read (hp : p.readsAt l x u) (c d w : ℤ) :
    (p.times c d w).readsAt l x (((c:ℚ)+d*l*x+w*l^2)*u) := by
  obtain ⟨r,rfl⟩ := hp
  refine ⟨(c+d*l*x+w*l^2)*r+(d*x+w*l)*x*(p.g+p.k*x^2)+w*(p.a+p.b*x^2),?_⟩
  simp only [val,times]
  push_cast
  ring

end Cubic

open Cubic

def make (Z S W : ℤ) : ℕ → Cubic × Cubic
  | 0 => (⟨0,Z,0,0,0,0⟩,⟨1,2*Z,0,2*Z*(Z-S),-2*Z*W,0⟩)
  | j+1 =>
    let prev := make Z S W j
    (prev.1.times (j+1) Z 0,prev.1.plus (prev.2.times (2*((j:ℤ)-1)) (2*(Z-S)) (-2*W)))

def coefficients (b i : ℕ) (Z S W : ℤ) :=
  let prev := make Z S W i
  if b=0 then prev.1.plus (prev.2.times ((i:ℤ)-1) (Z-S) (-W)) else prev.2

def observed (b i : ℕ) (N z : ℚ) :=
  if b=0 then bottom z i-(N+1-(z+i))*upper N z i else upper N z i

theorem make_correct (Z S W l x : ℤ) (i : ℕ) :
    let z := (Z:ℚ)*l*x
    let N := (S:ℚ)*l*x+W*l^2
    let p := make Z S W i
    p.1.readsAt l x (bottom z i) ∧ p.2.readsAt l x (upper N z i) := by
  induction i with
  | zero =>
    constructor <;> refine ⟨0,?_⟩ <;> simp only [make,val,bottom,upper] <;> push_cast <;> ring
  | succ j ih =>
    dsimp only [make]
    constructor
    · convert scale_read ih.1 ((j:ℤ)+1) Z 0 using 1
      rw [bottom]
      push_cast
      ring
    convert add_read ih.1 (scale_read ih.2 (2*((j:ℤ)-1)) (2*(Z-S)) (-2*W)) using 1
    rw [upper]
    push_cast
    ring

theorem coefficient_read (b i : ℕ) (Z S W l x : ℤ) :
    (coefficients b i Z S W).readsAt l x
      (observed b i ((S:ℚ)*l*x+W*l^2) ((Z:ℚ)*l*x)) := by
  obtain ⟨left,right⟩ := make_correct Z S W l x i
  dsimp only [coefficients,observed]
  split
  · convert add_read left (scale_read right ((i:ℤ)-1) (Z-S) (-W)) using 1
    push_cast
    ring
  exact right

end Stripes.Fixed
