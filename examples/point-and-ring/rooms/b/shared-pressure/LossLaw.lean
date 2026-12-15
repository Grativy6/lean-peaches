import TwoArms

/-! Rate of the pressure discrepancy. In spectral coordinates it is
the sum of the squared center value and a decreasing quadratic form.
This expands the positive part of the earlier StrictPressure derivative. -/
noncomputable section
namespace RingLab.SharedPressure
open Finset Real Set MeasureTheory RingLab.Mixture RingLab.Gauge
variable {ι : Type} [Fintype ι]

def gram (n : ℕ) (w u : ι → ℝ) :=
  ∑ i, ∑ j, w i*w j*((1/(u i+u j))^(n+1)*(n.factorial:ℝ))

theorem gram_pos (n : ℕ) (w u : ι → ℝ) (pos : ∀ i, 0 < u i) :
    0 ≤ gram n w u := by
  rw [gram,←(Band.moments n w u pos).2]
  apply setIntegral_nonneg measurableSet_Ioi
  intro x h
  have : 0 < x := h
  positivity

variable (c a : ι → ℝ)

def w (a : ι → ℝ) (x : ℝ) (i : ι) := width (a i) (1/2) x
def m (x : ℝ) (i : ι) := c i/w a x i
def h (x : ℝ) := ∑ i, c i/(w a x i)^2
def j (x : ℝ) := 2*gram 1 (m c a x) (w a x)
def loss (x : ℝ) := h c a x ^ 2 + j c a x
def pressure (x : ℝ) := (gram 0 (m c a x) (w a x))/2

omit [Fintype ι] in
theorem w_pos (ha : ∀ i, 0<a i) {x : ℝ} (hx : 0≤x) (i : ι) :
    0 < w a x i := positive (ha i) (by norm_num) hx

omit [Fintype ι] in
theorem w_deriv (x : ℝ) (i : ι) :
    HasDerivAt (fun t => w a t i) 2 x := by
  have h0 := width' (a i) (1/2) x
  norm_num only [show (4:ℝ)*(1/2)=2 by norm_num] at h0
  exact h0

theorem actual (ha : ∀ i, 0<a i) {x : ℝ} (hx : 0≤x) :
    pressure c a x = well (g c a (1/2)) x := by
  rw [well,(pairings c a c a hx ha ha).2,pressure,gram]
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro k _
  simp only [m,w,Nat.factorial_zero,Nat.cast_one,Nat.zero_add,pow_one,mul_one]
  have p := positive (ha i) (by norm_num : (0:ℝ)<1/2) hx
  have q := positive (ha k) (by norm_num : (0:ℝ)<1/2) hx
  field_simp

theorem j_nonneg (ha : ∀ i, 0<a i) {x : ℝ} (hx : 0≤x) :
    0 ≤ j c a x := mul_nonneg (by norm_num) (gram_pos _ _ _ (w_pos a ha hx))

private theorem change {f g : ℝ → ℝ} {x : ℝ} (u : HasDerivAt f 2 x)
    (v : HasDerivAt g 2 x) (p : 0<f x) (q : 0<g x) (B C : ℝ) :
    HasDerivAt (fun t => B/f t*(C/g t)*(1/(f t+g t))/2)
      (-(B/f x^2*(C/g x^2)+2*(B/f x*(C/g x)*(1/(f x+g x))^2))) x := by
  have d := ((hasDerivAt_const x (B*C)).fun_div
    ((u.fun_mul v).fun_mul (u.fun_add v)) (by positivity)).div_const 2
  convert d using 1 <;> try rfl
  · funext t
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  · field_simp
    ring

theorem derivative (ha : ∀ i, 0<a i) {x : ℝ} (hx : 0≤x) :
    HasDerivAt (pressure c a) (-loss c a x) x := by
  have d := HasDerivAt.fun_sum (u:=univ) fun i _ =>
    HasDerivAt.fun_sum (u:=univ) fun k _ => change (w_deriv a x i) (w_deriv a x k)
      (w_pos a ha hx i) (w_pos a ha hx k) (c i) (c k)
  convert d using 1 <;> try rfl
  · funext y
    simp [pressure,gram,m,Finset.sum_div]
  · simp only [loss,h,j,gram, m,Nat.factorial_one,Nat.cast_one,mul_one]
    rw [sq,sum_mul_sum]
    simp only [sum_neg_distrib,sum_add_distrib,mul_sum]

private theorem fall {f g : ℝ → ℝ} {x : ℝ} (u : HasDerivAt f 2 x)
    (v : HasDerivAt g 2 x) (p : 0<f x) (q : 0<g x) (B C : ℝ) :
    HasDerivAt (fun t => 2*(B/f t*(C/g t)*(1/(f t+g t))^2))
      (-(4*(B/f x^2*(C/g x^2)*(1/(f x+g x))) +
        8*(B/f x*(C/g x)*((1/(f x+g x))^3*2)))) x := by
  have d := (hasDerivAt_const x (2*B*C)).fun_div
    ((u.fun_mul v).fun_mul ((u.fun_add v).fun_pow 2)) (by positivity)
  convert d using 1 <;> try rfl
  · funext t
    simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow]
    ring
  · field_simp
    ring

theorem j_fall (ha : ∀ i, 0<a i) {x : ℝ} (hx : 0≤x) :
    HasDerivAt (j c a) (-(4*gram 0 (fun i => c i/(w a x i)^2) (w a x) +
        8*gram 2 (m c a x) (w a x))) x := by
  have d := HasDerivAt.fun_sum (u:=univ) fun i _ =>
    HasDerivAt.fun_sum (u:=univ) fun k _ => fall (w_deriv a x i) (w_deriv a x k)
      (w_pos a ha hx i) (w_pos a ha hx k) (c i) (c k)
  convert d using 1 <;> try rfl
  · funext y
    simp [j,gram,m,mul_sum]
  · norm_num [gram,m,Nat.factorial,sum_neg_distrib,sum_add_distrib,mul_sum]

theorem decreasing_j (ha : ∀ i, 0<a i) : AntitoneOn (j c a) (Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · exact fun x hx => (j_fall c a ha hx).continuousAt.continuousWithinAt
  · exact fun x hx => (j_fall c a ha (interior_subset hx)).differentiableAt.differentiableWithinAt
  intro x hx
  have r : 0≤x := interior_subset hx
  rw [(j_fall c a ha r).deriv]
  exact neg_nonpos.mpr (add_nonneg
    (mul_nonneg (by norm_num) (gram_pos _ _ _ (w_pos a ha r)))
    (mul_nonneg (by norm_num) (gram_pos _ _ _ (w_pos a ha r))))

#print axioms gram_pos
#print axioms actual
#print axioms derivative
#print axioms j_fall
#print axioms decreasing_j
end RingLab.SharedPressure
