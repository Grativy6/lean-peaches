import ClosingRing
import Ledger

/- Reuse the earlier geometric closure rule. The bank is the number
   of terminal energy units available, not a quantum number. -/
noncomputable section
namespace Octagon
open ClosingRing Ledger Real

def oct : ℝ := √2 - 1

theorem inside : 0 < oct ∧ oct < 1 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hp := Real.sqrt_nonneg 2
  unfold oct
  constructor <;> nlinarith

/-- The normalized electrostatic budget is the cotangent of the
    same central angle used in the previous geometric study. -/
theorem cotangent (q : ℝ) : bank q = (tan (angle q))⁻¹ := by
  rw [bank, angle, tan_two_mul, tan_arctan, inv_div]

theorem full_iff {q : ℝ} (hq : 0 < q) : bank q = 1 ↔ q = oct := by
  rw [bank, div_eq_iff (by positivity : 2*q ≠ 0)]
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hp := Real.sqrt_nonneg 2
  unfold oct
  constructor
  · intro h
    have e : (q+1)^2 = (√2)^2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with e|e <;> linarith
  · rintro rfl
    linarith

theorem enough_iff {q : ℝ} (hq : 0 < q) : 1 ≤ bank q ↔ q ≤ oct := by
  rw [bank,le_div_iff₀ (by positivity : 0 < 2*q)]
  unfold oct
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hp := Real.sqrt_nonneg 2
  constructor <;> intro h <;> by_contra! bad <;> nlinarith

theorem oct_angle : angle oct = π/4 := by
  have h := (full_iff inside.1).mpr rfl
  rw [cotangent, inv_eq_one] at h
  have ha := angle_bounds inside.1 inside.2
  apply tan_inj_of_lt_of_lt_pi_div_two (by linarith [pi_pos,ha.1]) ha.2
      (by linarith [pi_pos]) (by linarith [pi_pos])
  rw [h,tan_pi_div_four]

theorem one_eighth : turn oct = 1/8 := by
  have h := turn_angle oct
  rw [oct_angle] at h
  apply mul_right_cancel₀ pi_pos.ne'
  linarith

theorem oct_closes : closes (turn oct) := by
  exact ⟨8,by decide,1,by rw [one_eighth];norm_num⟩

/-- A positive rational tangent at a rational turn cannot be strictly
    between 0 and 1. This is the previous two-ruler obstruction. -/
theorem small_excluded {θ : ℝ} (h : 0 < θ) (h' : θ < π/4)
    (a : ∃ r : ℚ, θ=(r:ℝ)*π) (t : ∃ r : ℚ, tan θ=(r:ℝ)) : False := by
  have ht := tan_pos_of_pos_of_lt_pi_div_two h (by linarith [pi_pos])
  have ht' := tan_lt_tan_of_nonneg_of_lt_pi_div_two h.le (by linarith [pi_pos]) h'
  rw [tan_pi_div_four] at ht'
  apply rational_ratio_no_return ht ht' t
  obtain ⟨r,e⟩ := a
  apply (closure_iff _).mpr
  refine ⟨r, ?_⟩
  rw [turn, arctan_tan (by linarith [pi_pos]) (by linarith [pi_pos]), e]
  exact mul_div_cancel_right₀ _ pi_pos.ne'

/-- For an acute rational multiple of pi, rational cotangent forces 45 degrees. -/
theorem acute_rational {θ : ℝ} (lo : 0 < θ) (hi : θ < π/2)
    (a : ∃ r : ℚ, θ=(r:ℝ)*π) (t : ∃ r : ℚ, (tan θ)⁻¹=(r:ℝ)) : θ=π/4 := by
  rcases lt_trichotomy θ (π/4) with l|e|g
  · exfalso
    apply small_excluded lo l a
    obtain ⟨r,hr⟩ := t
    exact ⟨r⁻¹, by rw [Rat.cast_inv,← hr,inv_inv]⟩
  · exact e
  · exfalso
    apply small_excluded (θ:=π/2-θ) (by linarith) (by linarith)
    · obtain ⟨r,hr⟩ := a
      refine ⟨1/2-r, ?_⟩
      push_cast
      rw [hr]
      ring
    · rwa [tan_pi_div_two_sub]

/-- Exact common return for angle and rational energy exchange.
    No mode count, winding number or experimental constant is supplied. -/
theorem simultaneous {q : ℝ} (hq : 0<q) (h1 : q<1) :
    closes (turn q) ∧ closes (bank q) ↔ q = oct := by
  constructor
  · rintro ⟨a,t⟩
    have h := angle_bounds hq h1
    rw [cotangent] at t
    have e := acute_rational h.1 h.2 (ring_rational a) ((closure_iff _).mp t)
    apply (full_iff hq).mp
    rw [cotangent,e,tan_pi_div_four,inv_one]
  · rintro rfl
    exact ⟨oct_closes,⟨1,by decide,1,by rw [(full_iff hq).mpr rfl];norm_num⟩⟩

/-- A nonzero rational multiplier of the budget leaves commensurability
    unchanged. The unit count in one trial can still change. -/
theorem rational_rescaling (a : ℚ) (ha : a ≠ 0) (x : ℝ) :
    closes ((a:ℝ)*x) ↔ closes x := by
  rw [closure_iff,closure_iff]
  constructor
  · rintro ⟨r,h⟩
    refine ⟨r/a, ?_⟩
    rw [Rat.cast_div,eq_div_iff (Rat.cast_ne_zero.mpr ha),mul_comm,h]
  · rintro ⟨r,rfl⟩
    exact ⟨a*r,by rw [Rat.cast_mul]⟩

theorem one_shape {q : ℝ} (lo : 0<q) (hi : q<1) {a : ℚ} (ha : 0<a) :
    closes (turn q) ∧ closes (atCut (a:ℝ) q q) ↔ q=oct := by
  rw [shape_scale lo, ← Rat.cast_ofNat (n:=2), ← Rat.cast_mul,
    rational_rescaling _ (by positivity), simultaneous lo hi]

end Octagon
