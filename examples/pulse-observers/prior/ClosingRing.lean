import Mathlib.NumberTheory.Niven
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/- A unit diameter, with the cut measured from the nearer endpoint.
   A turn is measured in revolutions. A ruler step is measured in diameters.
   No experimental constants, winding numbers or periods are prescribed. -/
noncomputable section
namespace ClosingRing
open Real

def foot (q : ℝ) := q^2/(1+q^2)
def height (q : ℝ) := q/(1+q^2)
def angle (q : ℝ) := 2 * arctan q
def turn (q : ℝ) := arctan q / π

/-- A positive number of identical steps makes a whole number of laps. -/
def closes (s : ℝ) := ∃ n : ℕ, 0<n ∧ ∃ w : ℤ, (n:ℝ)*s=(w:ℝ)

theorem closure_iff (s : ℝ) : closes s ↔ ∃ r : ℚ, s=(r:ℝ) := by
  constructor
  · rintro ⟨n,hn,w,h⟩
    refine ⟨(w:ℚ) / n, ?_⟩
    push_cast
    exact (eq_div_iff (by positivity : (n:ℝ) ≠ 0)).mpr ((mul_comm _ _).trans h)
  · rintro ⟨r,rfl⟩
    refine ⟨r.den,r.den_pos,r.num,?_⟩
    have he := congrArg (fun x : ℚ => (x:ℝ)) r.num_div_den
    push_cast at he
    have hd := r.den_pos
    exact (mul_comm _ _).trans ((eq_div_iff (by positivity : (r.den:ℝ) ≠ 0)).mp he.symm)

theorem semicircle (q : ℝ) :
    (foot q - 1/2)^2 + height q ^ 2 = (1/2:ℝ)^2 := by
  unfold foot height
  field_simp
  ring

theorem reads_ratio (q : ℝ) : height q / (1 - foot q) = q := by
  have h : 1 - foot q = 1/(1+q^2) := by unfold foot; field_simp; ring
  rw [h]
  unfold height
  field_simp

theorem cos_of_cut (q : ℝ) : cos (angle q) = 1-2*foot q := by
  rw [angle, cos_two_mul, cos_sq_arctan, foot]
  field_simp
  ring

theorem sin_of_cut (q : ℝ) : sin (angle q) = 2*height q := by
  rw [angle,sin_two_mul,sin_arctan,cos_arctan,height]
  have h : 0 < 1+q^2 := by positivity
  have hh := Real.sq_sqrt h.le
  field_simp
  nlinarith [congrArg (fun z : ℝ => q*z) hh]

theorem angle_bounds {q : ℝ} (low : 0 < q) (high : q < 1) :
    0 < angle q ∧ angle q < π / 2 := by
  have h := arctan_strictMono high
  rw [arctan_one] at h
  unfold angle
  constructor <;> linarith [arctan_pos.mpr low]

theorem turn_strict : StrictMono turn := by
  intro a b h
  exact div_lt_div_of_pos_right (arctan_strictMono h) pi_pos

theorem turn_zero : turn 0 = 0 := by simp [turn]
theorem turn_one : turn 1 = 1/4 := by
  rw [turn, arctan_one]
  have h := pi_pos
  field_simp

theorem turn_angle (q : ℝ) : angle q = (turn q * 2) * π := by
  unfold angle turn
  have h := pi_pos
  field_simp

theorem turn_inverse {t : ℝ} (lo : 0<t) (hi : t < 1/4) :
    turn (tan (t*π)) = t := by
  have a : 0 < t*π := mul_pos lo pi_pos
  have b : t*π < π/2 := by nlinarith [pi_pos]
  rw [turn, arctan_tan (by linarith [pi_pos]) b]
  exact mul_div_cancel_right₀ t pi_pos.ne'

/-- Even if a return is exact, permitting arbitrary windings allows a
    closing cut in every nonempty open interval of admissible ratios. -/
theorem dense_closures {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    ∃ q : ℝ, a < q ∧ q < b ∧ closes (turn q) := by
  obtain ⟨r,x,y⟩ := exists_rat_btwn (turn_strict hab)
  have lo : 0 < (r:ℝ) := turn_zero ▸ lt_of_le_of_lt (turn_strict.monotone ha) x
  have hi : (r:ℝ) < 1/4 := turn_one ▸ lt_of_lt_of_le y (turn_strict.monotone hb)
  have inv := turn_inverse lo hi
  refine ⟨tan (r*π), turn_strict.lt_iff_lt.mp ?_, turn_strict.lt_iff_lt.mp ?_,
    (closure_iff _).mpr ⟨r,inv⟩⟩
  · rwa [inv]
  · rwa [inv]

theorem ring_rational {q : ℝ} (h : closes (turn q)) :
    ∃ r : ℚ, angle q = (r:ℝ)*π := by
  obtain ⟨r,e⟩ := (closure_iff _).mp h
  refine ⟨r*2, ?_⟩
  rw [turn_angle,e]
  push_cast
  rfl

theorem acute_cos {t : ℝ} (a : 0<t) (b : t<π/2)
    (rat : ∃ r : ℚ, t = (r:ℝ)*π) (c : ∃ r : ℚ, cos t = (r:ℝ)) :
    t = π/3 := by
  have e := niven_angle_eq rat c ⟨a.le,by linarith [pi_pos]⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at e
  rcases e with e|e|e|e|e <;> linarith [pi_pos]

theorem foot_iff {q : ℝ} (lo : 0 < q) (hi : q < 1) :
    closes (turn q) ∧ closes (foot q) ↔ angle q = π/3 := by
  have h := angle_bounds lo hi
  constructor
  · rintro ⟨r,x⟩
    obtain ⟨f,e⟩ := (closure_iff _).mp x
    apply acute_cos h.1 h.2 (ring_rational r)
    refine ⟨1 - 2*f,?_⟩
    rw [cos_of_cut,e]
    push_cast
    rfl
  · intro a
    have h₁ := turn_angle q
    have h₂ := cos_of_cut q
    rw [a] at h₁
    rw [a,cos_pi_div_three] at h₂
    constructor
    · refine ⟨6,by decide,1,?_⟩
      push_cast
      apply mul_right_cancel₀ pi_pos.ne'
      linarith
    · exact ⟨4,by decide,1,by push_cast; linarith⟩

theorem height_iff {q : ℝ} (lo : 0 < q) (hi : q < 1) :
    closes (turn q) ∧ closes (height q) ↔ angle q = π/6 := by
  have h := angle_bounds lo hi
  constructor
  · rintro ⟨r,x⟩
    obtain ⟨u,hu⟩ := ring_rational r
    obtain ⟨f,e⟩ := (closure_iff _).mp x
    have t : π/2 - angle q = π/3 := by
      apply acute_cos (by linarith [h.2]) (by linarith [h.1])
      · refine ⟨1/2-u,?_⟩
        push_cast
        rw [hu]
        ring
      · refine ⟨2*f,?_⟩
        rw [cos_pi_div_two_sub,sin_of_cut,e]
        push_cast
        rfl
    linarith
  · intro a
    have h₁ := turn_angle q
    have h₂ := sin_of_cut q
    rw [a] at h₁
    rw [a,sin_pi_div_six] at h₂
    constructor
    · refine ⟨12,by decide,1,?_⟩
      push_cast
      apply mul_right_cancel₀ pi_pos.ne'
      linarith
    · exact ⟨4,by decide,1,by push_cast; linarith⟩

theorem no_joint_return {q : ℝ} (lo : 0 < q) (hi : q < 1) :
    ¬ (closes (turn q) ∧ closes (foot q) ∧ closes (height q)) := by
  rintro ⟨r,f,h⟩
  linarith [(foot_iff lo hi).mp ⟨r,f⟩, (height_iff lo hi).mp ⟨r,h⟩, pi_pos]

theorem foot_ratio_iff {q : ℝ} (lo : 0 < q) (hi : q < 1) :
    closes (turn q) ∧ closes (foot q) ↔ q = (√3)⁻¹ := by
  rw [foot_iff lo hi, ← arctan_inj (x := q) (y := (√3)⁻¹), arctan_inv_sqrt_three, angle]
  constructor <;> intro h <;> linarith

theorem height_ratio_iff {q : ℝ} (lo : 0 < q) (hi : q < 1) :
    closes (turn q) ∧ closes (height q) ↔ q = 2-√3 := by
  rw [height_iff lo hi]
  have calcRatio (x : ℝ) (h : angle x = π/6) : x = 2-√3 := by
    have s := sin_of_cut x
    have c := cos_of_cut x
    rw [h,sin_pi_div_six] at s
    rw [h,cos_pi_div_six] at c
    have hc : 0 < 1-foot x := by linarith [Real.sqrt_nonneg (3:ℝ)]
    rw [← reads_ratio x, div_eq_iff hc.ne']
    have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
    nlinarith [congrArg (fun t : ℝ => √3*t) c]
  constructor
  · exact calcRatio q
  · intro h
    have a : angle (tan (π/12)) = π/6 := by
      rw [angle, arctan_tan (by linarith [pi_pos]) (by linarith [pi_pos])]
      ring
    rw [h, ← calcRatio _ a]
    exact a

theorem away_from_small_ratios {q : ℝ} (lo : 0 < q) (hi : q < 1/4)
    (r : closes (turn q)) : ¬closes (foot q) ∧ ¬closes (height q) := by
  have hq : q < 1 := by linarith
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have ht : √3 < (7:ℝ)/4 := by nlinarith
  constructor
  · intro h
    have v := (foot_ratio_iff lo hq).mp ⟨r,h⟩
    have f := mul_inv_cancel₀ (by positivity : (√3:ℝ) ≠ 0)
    rw [← v] at f
    nlinarith
  · intro h
    linarith [(height_ratio_iff lo hq).mp ⟨r,h⟩]

/-- A finite decimal taken literally cannot close. A measured central
    estimate must not be treated as an exact law of nature. -/
theorem rational_ratio_no_return {q : ℝ} (lo : 0 < q) (hi : q < 1)
    (hq : ∃ r : ℚ, q=(r:ℝ)) : ¬ closes (turn q) := by
  intro h
  obtain ⟨r,rfl⟩ := hq
  have f : closes (foot r) := by
    apply (closure_iff _).mpr
    refine ⟨r^2/(1+r^2), ?_⟩
    simp [foot]
  have y : closes (height r) := by
    apply (closure_iff _).mpr
    refine ⟨r/(1+r^2), ?_⟩
    simp [height]
  exact no_joint_return lo hi ⟨h,f,y⟩

end ClosingRing
