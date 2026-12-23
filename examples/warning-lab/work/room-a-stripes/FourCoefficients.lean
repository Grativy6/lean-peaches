import Mathlib.Data.Nat.Choose.Basic

/- Direct arithmetic on the first four coefficients in the translated
   low interpolation polynomial. Later terms become multiples of 2^(4d).
   These finite checks are separate from the root-count argument. -/
namespace Stripes

structure Four where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
deriving DecidableEq, Repr

def prod (x y : ℤ) (f : Four) : Four :=
  ⟨x*f.a, x*f.b+y*f.a, x*f.c+y*f.b, x*f.d+y*f.c⟩

def plus (f g : Four) : Four :=
  ⟨f.a+g.a,f.b+g.b,f.c+g.c,f.d+g.d⟩

def stage (k a d : ℕ) : ℕ → Four × Four × ℕ
  | 0 => (⟨1,0,0,0⟩,⟨a,2^d,0,0⟩,1)
  | j+1 =>
    let (p,b,n) := stage k a d j
    let next := n*(k-j)/(j+1)
    let x := (a : ℤ) - (j+1)
    let w := (-2:ℤ)^(j+1)*next
    (plus (prod x (2^d) p) (prod w 0 b), prod x (2^d) b, next)

def low (k a d cutoff : ℕ) : Four := (stage k a d cutoff).1

def small (k a d cutoff v : ℕ) (c0 c1 c2 c3 : ℕ) : Bool :=
  let f := low k a d cutoff
  let m := (2:ℤ)^(v+1)
  let p := (2:ℤ)^v
  (v+1 ≤ 4*d) && f.a%m == c0*p && f.b%m == c1*p && f.c%m == c2*p && f.d%m == c3*p

def K : ℕ := 1082027908414798

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

theorem even_K : small K 138 8 15 23 0 0 1 0 = true := by decide +kernel
theorem odd_K : small K 99 54 104 201 0 0 1 0 = true := by decide +kernel

theorem even_left : small K 138 9 15 24 1 0 0 0 = true := by decide +kernel
theorem even_right : small K 394 9 15 23 1 0 0 0 = true := by decide +kernel
theorem odd_left : small K 99 55 104 202 1 0 0 0 = true := by decide +kernel
theorem odd_right : small K (99+2^54) 55 104 201 1 0 0 0 = true := by decide +kernel

end Stripes
