import FourReadings

/-! A lower bound for any finite set of angular samples and positive
energies, for every linear rule that reads the sine-four coordinate v.
The other four coefficients are free. -/
noncomputable section
namespace RingLab.AngularPower

open TwoTones Real
open scoped BigOperators

variable {ι : Type*} [Fintype ι] {t w c s : ι → ℝ}

def Measures (t w : ι → ℝ) := ∀ x : Signal, (∑ i, w i * value x (t i)) = x.v

structure Moments (w c s : ι → ℝ) : Prop where
  unit : ∀ i, c i ^ 2 + s i ^ 2 = 1
  base : ∑ i, w i = 0
  real : ∑ i, w i * c i = 0
  imag : ∑ i, w i * s i = 0
  cross : ∑ i, w i * (2*c i*s i) = 2

theorem moments (h : Measures t w) :
    Moments w (fun i => cos (2*t i)) (fun i => sin (2*t i)) := by
  refine ⟨fun i => cos_sq_add_sin_sq _,?_,?_,?_,?_⟩
  · simpa [value] using h ⟨1,0,0,0,0⟩
  · simpa [value] using h ⟨0,1,0,0,0⟩
  · simpa [value] using h ⟨0,0,1,0,0⟩
  · have h2 := h (tone 2)
    simp only [tone_eval] at h2
    change _ = 2 at h2
    refine Eq.trans ?_ h2
    apply Finset.sum_congr rfl
    intro i _
    rw [show 4*t i=2*(2*t i) by ring,sin_two_mul (2*t i)]
    ring

private theorem point (w a b : ℝ) : w*(2*a*b) ≤ |w| *(a^2+b^2) := by
  rcases le_total 0 w with h|h
  · rw [abs_of_nonneg h]
    apply mul_le_mul_of_nonneg_left _ h
    nlinarith [sq_nonneg (a-b)]
  · rw [abs_of_nonpos h]
    have := mul_le_mul_of_nonneg_left
      (show -(2*a*b)≤a^2+b^2 by nlinarith [sq_nonneg (a+b)]) (neg_nonneg.mpr h)
    linarith

private theorem shift (h : Moments w c s) (d x y : ℝ) :
    2*d^2 ≤ (d^2+x^2+y^2)*(∑ i, |w i|)
      - 2*d*x*(∑ i, |w i| *c i) - 2*d*y*(∑ i, |w i| *s i) := by
  have summed : (∑ i, (d^2*(w i*(2*c i*s i)) - 2*d*y*(w i*c i)
          - 2*d*x*(w i*s i) + 2*x*y*w i)) ≤
      ∑ i, ((d^2+x^2+y^2)*|w i|-2*d*x*(|w i| *c i)-2*d*y*(|w i| *s i)) := by
    apply Finset.sum_le_sum
    intro i _
    have rest := point (w i) (d*c i-x) (d*s i-y)
    have unit := congrArg (fun z => d^2*|w i| *z) (h.unit i)
    linarith
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,
    h.cross,h.real,h.imag,h.base] at summed
  linarith

private theorem product_nonneg {x y a b u v : ℝ} (ha : a^2+b^2=1) (hb : u^2+v^2=1) :
    0 ≤ |x| *|y| + (|x| *a)*(|y| *u) + (|x| *b)*(|y| *v) +
           x*y + (x*a)*(y*u) + (x*b)*(y*v) := by
  have l : 0≤|x| *|y|+x*y := by rw [←abs_mul]; linarith [neg_le_abs (x*y)]
  have r : 0≤1+a*u+b*v := by nlinarith [sq_nonneg (a+u),sq_nonneg (b+v)]
  linarith [mul_nonneg l r]

private theorem diagonal (h : Moments w c s) :
    4*(∑ i, w i^2) ≤ (∑ i, |w i|)^2+(∑ i, |w i| *c i)^2+(∑ i, |w i| *s i)^2 := by
  have out : (∑ i, 4*w i^2) ≤
      ∑ i, ∑ j, (|w i| *|w j| + (|w i| *c i)*(|w j| *c j) + (|w i| *s i)*(|w j| *s j)
        + w i*w j + (w i*c i)*(w j*c j) + (w i*s i)*(w j*s j)) := by
    apply Finset.sum_le_sum
    intro i hi
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => product_nonneg (h.unit i) (h.unit j)) hi)
    simp only [←sq,mul_pow,sq_abs]
    nlinarith [congrArg (fun z => w i^2*z) (h.unit i)]
  simp only [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum,
      h.base,h.real,h.imag] at out
  linarith

private theorem mass (h : Moments w c s) :
    2 ≤ (∑ i, |w i|) ∧ 16*(∑ i, w i^2) ≤ (∑ i, |w i|)^4 := by
  let T := ∑ i, |w i|
  let X := ∑ i, |w i| * c i
  let Y := ∑ i, |w i| * s i
  have low : 2≤T := by
    have e := shift h 1 0 0
    unfold T
    linarith
  have arc : X^2+Y^2 ≤ T^2-2*T := by
    have e := shift h T X Y
    change 2*T^2 ≤ (T^2+X^2+Y^2)*T-2*T*X*X-2*T*Y*Y at e
    apply le_of_mul_le_mul_left _ (by linarith : 0<T)
    linarith
  have d : 4*(∑ i,w i^2) ≤ T^2+X^2+Y^2 := diagonal h
  have a : 0≤T^2+2*T-4 := by nlinarith
  have b := mul_nonneg (show 0≤T by linarith)
    (mul_nonneg (show 0≤T-2 by linarith) a)
  refine ⟨low,?_⟩
  change _ ≤ T^4
  linarith

def expense (w J : ι → ℝ) := ∑ i, |w i| / √(J i)

private theorem allocation (w J : ι → ℝ) (pos : ∀ i, 0<J i) :
    (∑ i, |w i|)^4 ≤ (expense w J)^2 * ((∑ i, w i^2)*(∑ i, J i)) := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => √(|w i| / √(J i))) (fun i => √(|w i| * √(J i)))
  have norm (i : ι) :
      √(|w i| / √(J i)) * √(|w i| * √(J i))=|w i| := by
    rw [←sqrt_mul (by positivity)]
    have nz := (Real.sqrt_pos.mpr (pos i)).ne'
    rw [mul_comm |w i|,←mul_assoc,div_mul_cancel₀ _ nz,←sq,sqrt_sq (abs_nonneg _)]
  have sqA (i : ι) : √(|w i| / √(J i)) ^ 2=|w i| / √(J i) := sq_sqrt (by positivity)
  have sqB (i : ι) : √(|w i| * √(J i)) ^ 2=|w i| * √(J i) := sq_sqrt (by positivity)
  simp only [norm,sqA,sqB] at cs
  have endCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |w i|) (fun i => √(J i))
  simp only [sq_abs,fun i => sq_sqrt (pos i).le] at endCS
  have step := (sq_le_sq₀ (sq_nonneg _) ((sq_nonneg _).trans cs)).mpr cs
  rw [mul_pow,←pow_mul] at step
  exact step.trans (mul_le_mul_of_nonneg_left endCS (sq_nonneg _))

/-- The h-normalized uncertainty radius of every exact linear rule.
No common angle grid or equal allocation is assumed. -/
theorem all_positions (measure : Measures t w) (J : ι → ℝ) (pos : ∀ i, 0<J i) :
    16 ≤ (expense w J)^2 * ∑ i, J i := by
  obtain ⟨lo,hi⟩ := mass (moments measure)
  let T := ∑ i, |w i|
  have strictly : 0<T^4 := pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ)<2) lo) _
  have js : 0≤ ∑ i, J i := Finset.sum_nonneg (fun i _ => (pos i).le)
  have step := allocation w J pos
  have bound := mul_le_mul_of_nonneg_left hi (mul_nonneg (sq_nonneg (expense w J)) js)
  apply le_of_mul_le_mul_right _ strictly
  unfold T
  linarith

#print axioms moments
#print axioms all_positions

end RingLab.AngularPower
