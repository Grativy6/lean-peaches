import Arch14
noncomputable section
namespace Fourteen
open Polynomial Finset

-- Ordinary power basis, degree at most thirteen. All reductions use the
-- relation f(X)=0. The other basis below is for integral numerators.
structure E where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ
  g : ℤ
  h : ℤ
  i : ℤ
  j : ℤ
  k : ℤ
  l : ℤ
  m : ℤ
  n : ℤ
  deriving DecidableEq

namespace E
def const (a : ℤ) : E := ⟨a,0,0,0,0,0,0,0,0,0,0,0,0,0⟩
def plus (x y : E) : E := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d,x.e+y.e,x.f+y.f,x.g+y.g,x.h+y.h,x.i+y.i,x.j+y.j,x.k+y.k,x.l+y.l,x.m+y.m,x.n+y.n⟩
def scale (k : ℤ) (x : E) : E := ⟨k*x.a,k*x.b,k*x.c,k*x.d,k*x.e,k*x.f,k*x.g,k*x.h,k*x.i,k*x.j,k*x.k,k*x.l,k*x.m,k*x.n⟩
def shift (x : E) : E :=
  ⟨-87178291200*x.n,x.a-57424792320*x.n,x.b-30605906304*x.n,x.c+8346754416*x.n,x.d-11111159696*x.n,x.e+5043110072*x.n,x.f-1793239448*x.n,x.g+435638203*x.n,x.h-77889383*x.n,x.i+10081071*x.n,x.j-947947*x.n,x.k+62881*x.n,x.l-2821*x.n,x.m+77*x.n⟩
def mul (x y : E) : E :=
  plus (scale x.a y) (shift (plus (scale x.b y) (shift (plus (scale x.c y) (shift (plus (scale x.d y) (shift (plus (scale x.e y) (shift (plus (scale x.f y) (shift (plus (scale x.g y) (shift (plus (scale x.h y) (shift (plus (scale x.i y) (shift (plus (scale x.j y) (shift (plus (scale x.k y) (shift (plus (scale x.l y) (shift (plus (scale x.m y) (shift (scale x.n y))))))))))))))))))))))))))
def linear (c : ℤ) (x : E) : E := plus (scale c x) (scale (-1) (shift x))
def ev {R : Type} [CommRing R] (x : E) (z : R) : R :=
  x.a + x.b*z^1 + x.c*z^2 + x.d*z^3 + x.e*z^4 + x.f*z^5 + x.g*z^6 + x.h*z^7 + x.i*z^8 + x.j*z^9 + x.k*z^10 + x.l*z^11 + x.m*z^12 + x.n*z^13
def poly (x : E) : RawPoly := ev x X

theorem at_poly (x : E) {R : Type} [CommRing R] (z : R) :
    aeval z x.poly = x.ev z := by simp [poly,ev]

variable {R : Type} [CommRing R] (z : R)
theorem ev_const (k : ℤ) : (const k).ev z = (k:R) := by simp [ev,const]
theorem ev_plus (x y : E) : (plus x y).ev z = x.ev z + y.ev z := by
  simp only [ev,plus,Int.cast_add]; ring
theorem ev_scale (k : ℤ) (x : E) : (scale k x).ev z = k * x.ev z := by
  simp only [ev,scale,Int.cast_mul]; ring
theorem ev_shift (hz : Fourteen.f z = 0) (x : E) : x.shift.ev z = z * x.ev z := by
  unfold Fourteen.f at hz
  unfold ev shift
  push_cast
  linear_combination -(x.n:R) * hz
theorem ev_linear (hz : Fourteen.f z = 0) (k : ℤ) (x : E) :
    (linear k x).ev z = (k-z) * x.ev z := by
  simp only [linear, ev_plus,ev_scale,ev_shift z hz]
  push_cast
  ring
theorem ev_mul (hz : Fourteen.f z = 0) (x y : E) : (x.mul y).ev z = x.ev z * y.ev z := by
  simp only [mul,ev_plus,ev_scale,ev_shift z hz]
  unfold ev
  ring

end E

abbrev Poly := I → ℤ

-- Fourteen-term sums for concrete certificate reductions.
theorem sum_fourteen {S : Type} [AddCommMonoid S] (g : I → S) :
    (∑ i, g i) = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 + g 10 + g 11 + g 12 + g 13 := by
  unfold I at *
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,sum_empty,add_zero,add_assoc]
  rfl

end Fourteen
