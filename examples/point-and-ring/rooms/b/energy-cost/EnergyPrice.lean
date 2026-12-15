import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-! Algebra used by the delayed-clock energy estimates. The terms from
the two times live in different real Hilbert spaces. Heat kernel bounds
and the finite numerical enclosures are supplied separately. -/
noncomputable section
namespace RingLab.EnergyPrice
open scoped InnerProductSpace
open Set
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem centered {F Q : E} {h C : H} {w A c : ℝ} (pos : 0 < w)
    (earlier : ‖F‖^2 + ‖Q‖^2 - 2*c ≤ A)
    (later : w*‖h‖^2 ≤ A) (same : ⟪F,Q⟫_ℝ = c + ⟪h,C⟫_ℝ) :
    ‖F-Q‖^2 + w*‖h+(1/w) • C‖^2 ≤ 2*A + ‖C‖^2/w := by
  have sq : w*‖h+(1/w) • C‖^2 =
      w*‖h‖^2+2*⟪h,C⟫_ℝ+‖C‖^2/w := by
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul,mul_pow,
        Real.norm_eq_abs,sq_abs]
    field_simp
  rw [sq,norm_sub_sq_real,same]
  linarith only [earlier,later]

theorem two_costs (x u : E) (y v : H) {w : ℝ} (pos : 0 < w) :
    (⟪x,u⟫_ℝ+⟪y,v⟫_ℝ)^2 ≤ (‖x‖^2+‖y‖^2/w)*(‖u‖^2+w*‖v‖^2) := by
  have h := (abs_add_le ⟪x,u⟫_ℝ ⟪y,v⟫_ℝ).trans
    (add_le_add (abs_real_inner_le_norm x u) (abs_real_inner_le_norm y v))
  have a := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at a
  apply a.trans
  field_simp
  nlinarith only [sq_nonneg (w*‖x‖*‖v‖-‖y‖*‖u‖)]

theorem shift_back {x u : E} {y h C : H} {w price err : ℝ}
    (pos : 0<w) (target : price ≤ ⟪x,u⟫_ℝ+⟪y,h⟫_ℝ)
    (tiny : -err ≤ ⟪y,C⟫_ℝ) :
    price-err/w ≤ ⟪x,u⟫_ℝ+⟪y,h+(1/w) • C⟫_ℝ := by
  rw [inner_add_right,real_inner_smul_right]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left target pos.le,tiny]

/-- A single pair of dual vectors can cover an entire interval of scales. -/
theorem cover {a b l r h cap : ℝ} (ha : 0 ≤ a) (hl : 0 < l) (lr : l<r)
    (left : a*l+b/l < cap) (right : a*r+b/r < cap) (where_ : h∈Icc l r) :
    a*h+b/h < cap := by
  have hp := hl.trans_le where_.1
  have rp := hl.trans lr
  field_simp at left right ⊢
  by_cases edge : h = l
  · rw [edge]
    linarith only [left]
  have m := mul_lt_mul_of_pos_left right (sub_pos.mpr (lt_of_le_of_ne where_.1 (Ne.symm edge)))
  have n := mul_le_mul_of_nonneg_left left.le (sub_nonneg.mpr where_.2)
  have k := mul_nonneg (mul_nonneg ha (sub_nonneg.mpr where_.1)) (sub_nonneg.mpr where_.2)
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr lr.le)
  linarith only [m,n,mul_nonneg k (sub_nonneg.mpr lr.le)]

theorem exclude {x u : E} {y v : H} {w budget price : ℝ} (pos : 0<w)
    (pay : ‖u‖^2+w*‖v‖^2 ≤ budget) (p : 0<price)
    (limit : (‖x‖^2+‖y‖^2/w)*budget < price^2) :
    ⟪x,u⟫_ℝ+⟪y,v⟫_ℝ < price := by
  have d : 0≤‖x‖^2+‖y‖^2/w :=
    add_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) pos.le)
  have bound := (two_costs x u y v pos).trans (mul_le_mul_of_nonneg_left pay d)
  by_contra! miss
  exact (bound.trans_lt limit).not_ge (pow_le_pow_left₀ p.le miss 2)

/-- Preserve strict comparisons while solving for exact pressure. -/
theorem matching {a b P T : ℝ} {pressure turn energy : ℝ → ℝ}
    {speed : ℝ → ℝ → ℝ} {R cap : ℝ} (ab : a ≤ b)
    (cont : ContinuousOn pressure (Icc a b))
    (lo : pressure a < P) (hi : P < pressure b)
    (other : ∀ t∈Icc a b, turn t = T ∧ energy t < cap ∧
      ∀ r∈Icc (0:ℝ) 3, |speed t r| < speed t R) :
    ∃ t∈Icc a b, pressure t = P ∧ turn t = T ∧ energy t < cap ∧
      ∀ r∈Icc (0:ℝ) 3, |speed t r| < speed t R := by
  obtain ⟨t,h,eq⟩ := intermediate_value_Icc ab cont (show P ∈ Icc _ _ from ⟨lo.le,hi.le⟩)
  exact ⟨t,h,eq,other t h⟩

/-- A continuous family holding the two readings and a verdict fixed
can be stopped at any intermediate energy, including an exact reading. -/
theorem exact_energy {a b cap : ℝ} {energy : ℝ → ℝ} {ok : ℝ → Prop}
    (ab : a ≤ b) (cont : ContinuousOn energy (Icc a b))
    (low : energy a ≤ cap) (high : cap ≤ energy b)
    (stable : ∀ t ∈ Icc a b, ok t) :
    ∃ t ∈ Icc a b, energy t = cap ∧ ok t := by
  obtain ⟨t,h,eq⟩ := intermediate_value_Icc ab cont (show cap ∈ Icc _ _ from ⟨low,high⟩)
  exact ⟨t,h,eq,stable t h⟩

#print axioms centered
#print axioms two_costs
#print axioms shift_back
#print axioms cover
#print axioms exclude
#print axioms matching
#print axioms exact_energy
end RingLab.EnergyPrice
