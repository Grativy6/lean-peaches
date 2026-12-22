import Matches8
noncomputable section
namespace Eight
open Polynomial Finset
open scoped ComplexConjugate

-- Integer coefficient vectors in the order 1, X, ..., X^7.
structure E where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ
  g : ℤ
  h : ℤ
  deriving DecidableEq

namespace E
def const (a : ℤ) : E := ⟨a,0,0,0,0,0,0,0⟩
def plus (x y : E) : E := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d,x.e+y.e,x.f+y.f,x.g+y.g,x.h+y.h⟩
def scale (k : ℤ) (x : E) : E := ⟨k*x.a,k*x.b,k*x.c,k*x.d,k*x.e,k*x.f,k*x.g,k*x.h⟩
def divide (x : E) (k : ℤ) : E := ⟨x.a/k,x.b/k,x.c/k,x.d/k,x.e/k,x.f/k,x.g/k,x.h/k⟩
def shift (x : E) : E :=
  ⟨-40320*x.h,x.a-25584*x.h,x.b-15980*x.h,x.c+4340*x.h,
    x.d-3969*x.h,x.e+1064*x.h,x.f-210*x.h,x.g+20*x.h⟩
def mul (x y : E) : E :=
  plus (scale x.a y) (shift (plus (scale x.b y) (shift (plus (scale x.c y) (shift (plus (scale x.d y) (shift (plus (scale x.e y) (shift (plus (scale x.f y) (shift (plus (scale x.g y) (shift (scale x.h y))))))))))))))
def linear (c : ℤ) (x : E) : E := plus (scale c x) (scale (-1) (shift x))
def ev {R : Type} [CommRing R] (x : E) (z : R) : R :=
  x.a + x.b*z + x.c*z^2 + x.d*z^3 + x.e*z^4 + x.f*z^5 + x.g*z^6 + x.h*z^7
def poly (x : E) : Poly := ev x X

theorem at_poly (x : E) {R : Type} [CommRing R] (z : R) :
    aeval z x.poly = x.ev z := by simp [poly,ev]

variable {R : Type} [CommRing R] (z : R)
theorem ev_const (k : ℤ) : (const k).ev z = (k:R) := by simp [ev,const]
theorem ev_plus (x y : E) : (plus x y).ev z = x.ev z + y.ev z := by
  simp only [ev,plus,Int.cast_add]; ring
theorem ev_scale (k : ℤ) (x : E) : (scale k x).ev z = k * x.ev z := by
  simp only [ev,scale,Int.cast_mul]; ring
theorem ev_shift (hz : Eight.f z = 0) (x : E) : x.shift.ev z = z * x.ev z := by
  unfold Eight.f at hz
  unfold ev shift
  push_cast
  linear_combination -(x.h:R) * hz
theorem ev_linear (hz : Eight.f z = 0) (k : ℤ) (x : E) :
    (linear k x).ev z = (k-z) * x.ev z := by
  simp only [linear, ev_plus,ev_scale,ev_shift z hz]
  push_cast
  ring
theorem ev_mul (hz : Eight.f z = 0) (x y : E) : (x.mul y).ev z = x.ev z * y.ev z := by
  simp only [mul,ev_plus,ev_scale,ev_shift z hz]
  unfold ev
  ring

end E

-- Conjugate factors give a nonnegative norm. An explicit partner with
-- product a power of two therefore certifies purity.
theorem norm_nonneg_int (g : Poly) : 0 ≤ N g := by
  obtain ⟨a,b,c,d,h⟩ := complex_split
  have cj (u : ℂ) : aeval (conj u) g = starRingEnd ℂ (aeval u g) := by
    have aux : (starRingEnd ℂ : ℂ →+* ℂ).comp (algebraMap ℤ ℂ) = algebraMap ℤ ℂ :=
      Subsingleton.elim _ _
    have he := g.hom_eval₂ (algebraMap ℤ ℂ) (starRingEnd ℂ : ℂ →+* ℂ) u
    rw [aux] at he
    rw [aeval_def,← he,aeval_def]
  have nn := prod_at _ h g
  rw [Fin.prod_univ_eight] at nn
  change (N g:ℂ) = aeval a g * aeval (conj a) g * aeval b g * aeval (conj b) g *
      aeval c g * aeval (conj c) g * aeval d g * aeval (conj d) g at nn
  rw [cj,cj,cj,cj,mul_assoc _ (aeval b g) _,mul_assoc _ (aeval c g) _,mul_assoc _ (aeval d g) _] at nn
  simp only [Complex.mul_conj] at nn
  have eq : (N g : ℝ) = Complex.normSq (aeval a g) * Complex.normSq (aeval b g) *
          Complex.normSq (aeval c g) * Complex.normSq (aeval d g) := by exact_mod_cast nn
  exact_mod_cast (show (0:ℝ) ≤ N g by
    rw [eq]
    repeat' first | apply mul_nonneg | apply Complex.normSq_nonneg)

theorem pure_partner (g y : Poly) (d : ℕ)
    (check : ∀ z : D, f z = 0 → aeval z g * aeval z y = 2^d) : Pure g := by
  obtain ⟨r,hr,_⟩ := padic_split
  have at_root (i : I) := check _ (root_at _ hr i)
  have eq : N g * N y = (2:ℤ)^(d*8) := by
    apply Int.cast_injective (α:=D)
    rw [Int.cast_mul,prod_at _ hr,prod_at _ hr,←prod_mul_distrib]
    simp only [at_root,prod_const,card_univ,Fintype.card_fin,Int.cast_pow,Int.cast_ofNat,pow_mul]
  have dvd : (N g).natAbs ∣ (2:ℕ)^(d*8) := by
    have q := congrArg Int.natAbs eq
    simp only [Int.natAbs_mul,Int.natAbs_pow] at q
    exact ⟨_,q.symm⟩
  obtain ⟨k,_,e⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dvd
  exact ⟨k,by rw [← Int.natAbs_of_nonneg (norm_nonneg_int g),e];simp⟩

end Eight
