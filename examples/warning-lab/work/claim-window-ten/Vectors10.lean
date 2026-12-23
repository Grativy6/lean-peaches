import Arch10
noncomputable section
namespace Ten
open Polynomial Finset

-- Ordinary power basis, degree at most nine. All reductions use the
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
  deriving DecidableEq

namespace E
def const (a : ℤ) : E := ⟨a,0,0,0,0,0,0,0,0,0⟩
def plus (x y : E) : E := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d,x.e+y.e,x.f+y.f,x.g+y.g,x.h+y.h,x.i+y.i,x.j+y.j⟩
def scale (k : ℤ) (x : E) : E := ⟨k*x.a,k*x.b,k*x.c,k*x.d,k*x.e,k*x.f,k*x.g,k*x.h,k*x.i,k*x.j⟩
def shift (x : E) : E :=
  ⟨-3628800*x.j,x.a-2342880*x.j,x.b-1368936*x.j,x.c+382060*x.j,x.d-408050*x.j,x.e+140595*x.j,x.f-36813*x.j,x.g+5790*x.j,x.h-600*x.j,x.i+35*x.j⟩
def mul (x y : E) : E :=
  plus (scale x.a y) (shift (plus (scale x.b y) (shift (plus (scale x.c y) (shift (plus (scale x.d y) (shift (plus (scale x.e y) (shift (plus (scale x.f y) (shift (plus (scale x.g y) (shift (plus (scale x.h y) (shift (plus (scale x.i y) (shift (scale x.j y))))))))))))))))))
def linear (c : ℤ) (x : E) : E := plus (scale c x) (scale (-1) (shift x))
def ev {R : Type} [CommRing R] (x : E) (z : R) : R :=
  x.a + x.b*z^1 + x.c*z^2 + x.d*z^3 + x.e*z^4 + x.f*z^5 + x.g*z^6 + x.h*z^7 + x.i*z^8 + x.j*z^9
def poly (x : E) : RawPoly := ev x X

theorem at_poly (x : E) {R : Type} [CommRing R] (z : R) :
    aeval z x.poly = x.ev z := by simp [poly,ev]

variable {R : Type} [CommRing R] (z : R)
theorem ev_const (k : ℤ) : (const k).ev z = (k:R) := by simp [ev,const]
theorem ev_plus (x y : E) : (plus x y).ev z = x.ev z + y.ev z := by
  simp only [ev,plus,Int.cast_add]; ring
theorem ev_scale (k : ℤ) (x : E) : (scale k x).ev z = k * x.ev z := by
  simp only [ev,scale,Int.cast_mul]; ring
theorem ev_shift (hz : Ten.f z = 0) (x : E) : x.shift.ev z = z * x.ev z := by
  unfold Ten.f at hz
  unfold ev shift
  push_cast
  linear_combination -(x.j:R) * hz
theorem ev_linear (hz : Ten.f z = 0) (k : ℤ) (x : E) :
    (linear k x).ev z = (k-z) * x.ev z := by
  simp only [linear, ev_plus,ev_scale,ev_shift z hz]
  push_cast
  ring
theorem ev_mul (hz : Ten.f z = 0) (x y : E) : (x.mul y).ev z = x.ev z * y.ev z := by
  simp only [mul,ev_plus,ev_scale,ev_shift z hz]
  unfold ev
  ring

end E

abbrev Poly := I → ℤ

-- Ten-term sums for concrete certificate reductions.
theorem sum_ten {S : Type} [AddCommMonoid S] (g : I → S) :
    (∑ i, g i) = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 := by
  unfold I at *
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,sum_empty,add_zero,add_assoc]
  rfl

end Ten
