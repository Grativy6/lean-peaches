import Matches6
noncomputable section
namespace Six
open Polynomial Finset
open scoped ComplexConjugate

-- Six integer coefficients, constant first. Multiplication by X uses
-- the relation f(X)=0. All certificate arithmetic is over integers.
structure E where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ
  deriving DecidableEq

namespace E
def const (a : ℤ) : E := ⟨a,0,0,0,0,0⟩
def plus (x y : E) : E := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d,x.e+y.e,x.f+y.f⟩
def scale (k : ℤ) (x : E) : E := ⟨k*x.a,k*x.b,k*x.c,k*x.d,k*x.e,k*x.f⟩
def shift (x : E) : E :=
  ⟨-720*x.f,x.a-444*x.f,x.b-304*x.f,x.c+75*x.f,x.d-55*x.f,x.e+9*x.f⟩
def mul (x y : E) : E :=
  plus (scale x.a y) (shift (plus (scale x.b y) (shift (plus (scale x.c y)
    (shift (plus (scale x.d y) (shift (plus (scale x.e y) (shift (scale x.f y))))))))))

def linear (c : ℤ) (x : E) : E := plus (scale c x) (scale (-1) (shift x))

def ev {R : Type} [CommRing R] (x : E) (z : R) : R :=
  x.a + x.b*z + x.c*z^2 + x.d*z^3 + x.e*z^4 + x.f*z^5

def poly (x : E) : Poly := ev x X

theorem at_poly (x : E) {R : Type} [CommRing R] (z : R) :
    aeval z x.poly = x.ev z := by simp [poly,ev]

variable {R : Type} [CommRing R] (z : R)
theorem ev_const (k : ℤ) : (const k).ev z = (k:R) := by simp [ev,const]
theorem ev_plus (x y : E) : (plus x y).ev z = x.ev z + y.ev z := by
  simp only [ev,plus,Int.cast_add]; ring
theorem ev_scale (k : ℤ) (x : E) : (scale k x).ev z = k * x.ev z := by
  simp only [ev,scale,Int.cast_mul]; ring
theorem ev_shift (hz : Six.f z = 0) (x : E) : x.shift.ev z = z * x.ev z := by
  unfold Six.f at hz
  unfold ev shift
  push_cast
  linear_combination -(x.f:R) * hz
theorem ev_linear (hz : Six.f z = 0) (k : ℤ) (x : E) :
    (linear k x).ev z = (k-z) * x.ev z := by
  simp only [linear, ev_plus,ev_scale,ev_shift z hz]
  push_cast
  ring
theorem ev_mul (hz : Six.f z = 0) (x y : E) : (x.mul y).ev z = x.ev z * y.ev z := by
  simp only [mul,ev_plus,ev_scale,ev_shift z hz]
  unfold ev
  ring

end E

-- Conjugate factors give a nonnegative norm. An explicit partner with
-- product a power of two therefore certifies purity.
theorem norm_nonneg_int (g : Poly) : 0 ≤ N g := by
  obtain ⟨a,b,c,h⟩ := complex_split
  have cj (u : ℂ) : aeval (conj u) g = starRingEnd ℂ (aeval u g) := by
    have aux : (starRingEnd ℂ : ℂ →+* ℂ).comp (algebraMap ℤ ℂ) = algebraMap ℤ ℂ :=
      Subsingleton.elim _ _
    have he := g.hom_eval₂ (algebraMap ℤ ℂ) (starRingEnd ℂ : ℂ →+* ℂ) u
    rw [aux] at he
    rw [aeval_def,← he,aeval_def]
  have nn := prod_at _ h g
  rw [Fin.prod_univ_six] at nn
  change (N g:ℂ) = aeval a g * aeval (conj a) g * aeval b g * aeval (conj b) g *
      aeval c g * aeval (conj c) g at nn
  rw [cj,cj,cj,mul_assoc _ (aeval b g) _,mul_assoc _ (aeval c g) _] at nn
  simp only [Complex.mul_conj] at nn
  have eq : (N g : ℝ) = Complex.normSq (aeval a g) * Complex.normSq (aeval b g) *
          Complex.normSq (aeval c g) := by exact_mod_cast nn
  exact_mod_cast (show (0:ℝ) ≤ N g by
    rw [eq]
    exact mul_nonneg (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _))

theorem pure_partner (g y : E) (d : ℕ) (check : g.mul y = E.const (2^d)) :
    Pure g.poly := by
  obtain ⟨r,hr,_⟩ := padic_split
  have at_root (i : I) : aeval (r i) g.poly * aeval (r i) y.poly = (2:D)^d := by
    rw [E.at_poly,E.at_poly,← E.ev_mul _ (root_at r hr i),check,E.ev_const]
    push_cast
    rfl
  have eq : N g.poly * N y.poly = (2:ℤ)^(d*6) := by
    apply Int.cast_injective (α:=D)
    rw [Int.cast_mul,prod_at _ hr,prod_at _ hr,←prod_mul_distrib]
    simp only [at_root,prod_const,card_univ,Fintype.card_fin,Int.cast_pow,Int.cast_ofNat,pow_mul]
  have dvd : (N g.poly).natAbs ∣ (2:ℕ)^(d*6) := by
    have q := congrArg Int.natAbs eq
    simp only [Int.natAbs_mul,Int.natAbs_pow] at q
    exact ⟨_,q.symm⟩
  obtain ⟨k,_,e⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dvd
  exact ⟨k,by rw [← Int.natAbs_of_nonneg (norm_nonneg_int g.poly),e];simp⟩

end Six
