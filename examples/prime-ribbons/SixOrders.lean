import Ribbon

/-!
# Exactly four unit-area readings, six weighted readings

All statements apply to any angle strictly between three quarters
of pi and pi. The GPPR golden phase lies strictly inside this range.
-/
noncomputable section
namespace PrimeRibbon
open Route Real

def golden : ℝ := π*(3-√5)
def Window (t : ℝ) := π - π/4 < t ∧ t < π

theorem inside : Window golden := by
  have lo : 2 < √5 := by
    have := sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
    nlinarith [sqrt_nonneg 5]
  have hi : √5 < 9/4 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  unfold Window golden
  constructor
  · nlinarith [mul_lt_mul_of_pos_left hi pi_pos]
  nlinarith [mul_lt_mul_of_pos_left lo pi_pos]

/-- Normalize the second harmonic by the first. This is the only
estimate in the six-way separation that uses the angular window. -/
theorem ratio {t : ℝ} (ok : Window t) :
    0 < sin t ∧ √2 * sin t < -sin (2*t) ∧ -sin (2*t) < 2*sin t := by
  have hp := Real.pi_pos
  obtain ⟨lo,hi⟩ := ok
  have pos := sin_pos_of_pos_of_lt_pi (by linarith : 0<t) hi
  have a := cos_lt_cos_of_nonneg_of_le_pi (by linarith) hi.le lo
  rw [cos_pi_sub,cos_pi_div_four] at a
  have b := cos_lt_cos_of_nonneg_of_le_pi (by linarith) le_rfl hi
  rw [cos_pi] at b
  rw [sin_two_mul]
  exact ⟨pos,by nlinarith [mul_lt_mul_of_pos_right a pos],
    by nlinarith [mul_lt_mul_of_pos_right b pos]⟩

def bucket : Route → ℕ
  | r235 => 0
  | r253 | r325 => 1
  | r352 | r523 => 2
  | r532 => 3

/-- Was factor 2 observed before factor 3? -/
def before23 : Route → Bool
  | r235 | r253 | r523 => true
  | r325 | r352 | r532 => false

theorem unit_classes {t : ℝ} (ok : Window t) (r s : Route) :
    discrepancy (unit t) r = discrepancy (unit t) s ↔ bucket r=bucket s := by
  obtain ⟨pos,a,b⟩ := ratio ok
  have rt : (1:ℝ) < √2 := by nlinarith [sqrt_nonneg 2,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have lo := (lt_mul_of_one_lt_left pos rt).trans a
  rw [unit_area,unit_area]
  cases r <;> cases s <;> norm_num [bucket,score] <;> linarith only [pos,lo,b]

def routes : Finset Route := {r235,r253,r325,r352,r523,r532}

theorem four_labels : routes.image bucket = {0,1,2,3} := by decide +kernel

theorem collision (t : ℝ) :
    discrepancy (unit t) r253 = discrepancy (unit t) r325 ∧ before23 r253 ≠ before23 r325 := by
  rw [unit_area,unit_area]
  exact ⟨rfl,by decide⟩

theorem one_bit {t : ℝ} (ok : Window t) :
    Function.Injective (fun r => (discrepancy (unit t) r, before23 r)) := by
  intro r s eq
  have a := (unit_classes ok r s).mp (congrArg Prod.fst eq)
  have b : before23 r=before23 s := congrArg Prod.snd eq
  cases r <;> cases s <;> simp_all [bucket,before23]

theorem bounds {t : ℝ} (ok : Window t) :
    0 < √2*sin t ∧ √2*sin t < √6*sin t ∧
    √6*sin t < -(√3*sin (2*t)) ∧ -(√3*sin (2*t)) < √2*sin t + √6*sin t := by
  obtain ⟨pos,lo,hi⟩ := ratio ok
  have h₂ : (1:ℝ) < √2 := by nlinarith [sqrt_nonneg 2,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have h₆ : 2 < √6 := by nlinarith [sqrt_nonneg 6,sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]
  have gap : 2*√3 < √2 + √6 := by
    nlinarith [sqrt_nonneg 3, sq_sqrt (by norm_num : (0:ℝ) ≤ 3),
      sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]
  have a : √3 * √2 = √6 := by rw [←sqrt_mul (by norm_num : (0:ℝ) ≤ 3)]; norm_num
  have b := mul_lt_mul_of_pos_left lo (by positivity : 0 < √3)
  rw [←mul_assoc,a,mul_neg] at b
  refine ⟨by positivity, mul_lt_mul_of_pos_right (sqrt_lt_sqrt (by norm_num) (by norm_num)) pos,b,?_⟩
  have x := mul_lt_mul_of_pos_left hi (by positivity : 0 < √3)
  linarith [mul_lt_mul_of_pos_right gap pos]

theorem distinguish {a b c : ℝ} (ab : a<b) (lo : b < -c) (hi : -c<a+b) :
    Function.Injective (score a b c) := by
  intro r s eq
  cases r <;> cases s <;> simp only [score] at eq <;> first | rfl | linarith

theorem six {t : ℝ} (ok : Window t) :
    Function.Injective (discrepancy (vogel t)) := by
  obtain ⟨_,b,c,d⟩ := bounds ok
  intro r s eq
  rw [vogel_area,vogel_area] at eq
  exact distinguish b c d eq

end PrimeRibbon
