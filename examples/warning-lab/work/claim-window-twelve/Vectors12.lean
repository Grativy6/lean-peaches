import Arch12
noncomputable section
namespace Twelve
open Polynomial Finset

-- Ordinary power basis, degree at most eleven. All reductions use the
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
  deriving DecidableEq

namespace E
def const (a : ℤ) : E := ⟨a,0,0,0,0,0,0,0,0,0,0,0⟩
def plus (x y : E) : E := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d,x.e+y.e,x.f+y.f,x.g+y.g,x.h+y.h,x.i+y.i,x.j+y.j,x.k+y.k,x.l+y.l⟩
def scale (k : ℤ) (x : E) : E := ⟨k*x.a,k*x.b,k*x.c,k*x.d,k*x.e,k*x.f,k*x.g,k*x.h,k*x.i,k*x.j,k*x.k,k*x.l⟩
def shift (x : E) : E :=
  ⟨-479001600*x.l,x.a-312888960*x.l,x.b-173699712*x.l,x.c+48306984*x.l,x.d-58206676*x.l,x.e+23551110*x.l,x.f-7374191*x.l,x.g+1508562*x.l,x.h-218823*x.l,x.i+21450*x.l,x.j-1397*x.l,x.k+54*x.l⟩
def mul (x y : E) : E :=
  plus (scale x.a y) (shift (plus (scale x.b y) (shift (plus (scale x.c y) (shift (plus (scale x.d y) (shift (plus (scale x.e y) (shift (plus (scale x.f y) (shift (plus (scale x.g y) (shift (plus (scale x.h y) (shift (plus (scale x.i y) (shift (plus (scale x.j y) (shift (plus (scale x.k y) (shift (scale x.l y))))))))))))))))))))))
def linear (c : ℤ) (x : E) : E := plus (scale c x) (scale (-1) (shift x))
def ev {R : Type} [CommRing R] (x : E) (z : R) : R :=
  x.a + x.b*z^1 + x.c*z^2 + x.d*z^3 + x.e*z^4 + x.f*z^5 + x.g*z^6 + x.h*z^7 + x.i*z^8 + x.j*z^9 + x.k*z^10 + x.l*z^11
def poly (x : E) : RawPoly := ev x X

theorem at_poly (x : E) {R : Type} [CommRing R] (z : R) :
    aeval z x.poly = x.ev z := by simp [poly,ev]

variable {R : Type} [CommRing R] (z : R)
theorem ev_const (k : ℤ) : (const k).ev z = (k:R) := by simp [ev,const]
theorem ev_plus (x y : E) : (plus x y).ev z = x.ev z + y.ev z := by
  simp only [ev,plus,Int.cast_add]; ring
theorem ev_scale (k : ℤ) (x : E) : (scale k x).ev z = k * x.ev z := by
  simp only [ev,scale,Int.cast_mul]; ring
theorem ev_shift (hz : Twelve.f z = 0) (x : E) : x.shift.ev z = z * x.ev z := by
  unfold Twelve.f at hz
  unfold ev shift
  push_cast
  linear_combination -(x.l:R) * hz
theorem ev_linear (hz : Twelve.f z = 0) (k : ℤ) (x : E) :
    (linear k x).ev z = (k-z) * x.ev z := by
  simp only [linear, ev_plus,ev_scale,ev_shift z hz]
  push_cast
  ring
theorem ev_mul (hz : Twelve.f z = 0) (x y : E) : (x.mul y).ev z = x.ev z * y.ev z := by
  simp only [mul,ev_plus,ev_scale,ev_shift z hz]
  unfold ev
  ring

end E

abbrev Poly := I → ℤ

-- Twelve-term sums for concrete certificate reductions.
theorem sum_twelve {S : Type} [AddCommMonoid S] (g : I → S) :
    (∑ i, g i) = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 + g 10 + g 11 := by
  unfold I at *
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,sum_empty,add_zero,add_assoc]
  rfl

end Twelve
