import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! For two time intervals, divide the work by the reference work in
each interval separately. The ratios are quadratic in the correction.
The interval estimates for the coefficients are external. -/

noncomputable section
namespace RingLab.History
open Set

def quadratic (a b c x : ℝ) : ℝ := a + x*(b+x*c)

/-- A root for the difference of the two normalized work polynomials. -/
theorem cancellation {a b c : ℝ}
    (ha : a ∈ Icc (-0.00574) (-0.00364))
    (hb : b ∈ Icc (-2.09) (-1.81))
    (hc : c ∈ Icc (-1.46) (-1.29)) :
    ∃ x ∈ Icc (-0.004 : ℝ) (-0.001), quadratic a b c x = 0 := by
  have h : Continuous (quadratic a b c) := by unfold quadratic; fun_prop
  have lo : quadratic a b c (-0.001) ≤ 0 := by
    unfold quadratic
    linarith only [ha.2,hb.1,hc.2]
  have hi : 0 ≤ quadratic a b c (-0.004) := by
    unfold quadratic
    linarith only [ha.1,hb.2,hc.1]
  exact intermediate_value_Icc' (by norm_num : (-0.004:ℝ) ≤ -0.001)
    h.continuousOn ⟨lo,hi⟩

/-- A common rescaling matches both cumulative meter levels. -/
theorem two_levels {early late : ℝ → ℝ} {a b c first extra : ℝ}
    (ha : a ∈ Icc (-0.00574) (-0.00364))
    (hb : b ∈ Icc (-2.09) (-1.81))
    (hc : c ∈ Icc (-1.46) (-1.29))
    (poly : ∀ x, early x - late x = quadratic a b c x)
    (pos : ∀ x ∈ Icc (-0.004:ℝ) (-0.001), 0 < early x) :
    ∃ x ∈ Icc (-0.004:ℝ) (-0.001), ∃ s : ℝ, 0 < s ∧
      s^2 * (early x * first) = first ∧
      s^2 * (early x * first + late x * extra) = first + extra := by
  obtain ⟨x,hx,root⟩ := cancellation ha hb hc
  have equal : early x = late x := sub_eq_zero.mp ((poly x).trans root)
  have p := pos x hx
  refine ⟨x,hx,Real.sqrt (early x)⁻¹,Real.sqrt_pos.mpr (inv_pos.mpr p),?_⟩
  rw [Real.sq_sqrt (inv_pos.mpr p).le, ← equal, mul_add]
  simp only [← mul_assoc, inv_mul_cancel₀ p.ne', one_mul, and_self]

/-- The initial narrow correction preserves both angular positivity and
negative angular slope, by the two respective relative bounds. -/
theorem signs {x h d : ℝ} (hx : x ∈ Icc (-0.004:ℝ) (-0.001))
    (hh : h ≤ 16) (hd : d ≤ 64) : 0 < 1+x*h ∧ 0 < 1+x*d := by
  have hn : x ≤ 0 := by linarith only [hx.2]
  constructor
  · linarith only [mul_le_mul_of_nonpos_left hh hn,hx.1]
  · linarith only [mul_le_mul_of_nonpos_left hd hn,hx.1]

#print axioms cancellation
#print axioms two_levels
#print axioms signs
end RingLab.History
