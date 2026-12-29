import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- #036 · Squared-distance classes for the twelve cyclic placements.
   The five classes at one vertex have sizes 1, 1, 1, 4, 4. -/
namespace Thirty
noncomputable section
local notation "g" => Real.goldenRatio

def count (t : ℝ) : ℕ :=
  6 + (if 4 * t^2 = 4 then 6 else 0)
    + (if 4 + 4 * t^2 = 4 then 6 else 0)
    + (if 2 * (1 + t^2 - t) = 4 then 24 else 0)
    + (if 2 * (1 + t^2 + t) = 4 then 24 else 0)

def Shortest (t : ℝ) : Prop :=
  4 ≤ 4 * t^2 ∧ 4 ≤ 4 + 4 * t^2 ∧
  4 ≤ 2 * (1 + t^2 - t) ∧ 4 ≤ 2 * (1 + t^2 + t)

theorem twin_ratio : g⁻¹ = g - 1 := by
  rw [Real.inv_goldenRatio]
  linarith [Real.goldenRatio_add_goldenConj]

theorem plus_root (x : ℝ) (pos : 0 < x) :
    x^2 = x + 1 ↔ x = g := by
  constructor
  · intro hx
    have hh : (x - g) * (x + g - 1) = 0 := by
      nlinarith [Real.goldenRatio_sq]
    rcases mul_eq_zero.mp hh with h | h <;> linarith [Real.one_lt_goldenRatio]
  · rintro rfl
    exact Real.goldenRatio_sq

theorem two_polynomials (t : ℝ) (ht : 0 < t) :
    count t = 30 ↔ t^2 = t + 1 ∨ t^2 + t = 1 := by
  have diagonal : 4 + 4 * t^2 ≠ 4 := by nlinarith
  unfold count
  rw [ite_eq_right diagonal]
  constructor
  · intro h
    by_cases a : 2 * (1 + t^2 - t) = 4
    · left; linarith
    by_cases b : 2 * (1 + t^2 + t) = 4
    · right; linarith
    rw [ite_eq_right a, ite_eq_right b] at h
    split at h <;> contradiction
  · rintro (a | b)
    · rw [ite_eq_right (show 4 * t^2 ≠ 4 by linarith),
          ite_eq_left (show 2 * (1 + t^2 - t) = 4 by linarith),
          ite_eq_right (show 2 * (1 + t^2 + t) ≠ 4 by linarith)]
    · rw [ite_eq_right (show 4 * t^2 ≠ 4 by linarith),
          ite_eq_right (show 2 * (1 + t^2 - t) ≠ 4 by linarith),
          ite_eq_left (show 2 * (1 + t^2 + t) = 4 by linarith)]

theorem thirty_iff (t : ℝ) (ht : 0 < t) :
    count t = 30 ↔ t = g ∨ t = g⁻¹ := by
  rw [two_polynomials t ht, plus_root t ht, twin_ratio]
  apply or_congr_right
  have h := plus_root (t + 1) (by linarith)
  constructor
  · intro eq
    have b := h.mp (by nlinarith)
    linarith
  · intro eq
    have b := h.mpr (by linarith)
    nlinarith

theorem edges_iff (t : ℝ) (ht : 0 < t) :
    count t = 30 ∧ Shortest t ↔ t = g := by
  rw [two_polynomials t ht, ← plus_root t ht]
  unfold Shortest
  constructor
  · rintro ⟨a | b, _, _, c, _⟩
    · exact a
    · linarith
  · intro a
    exact ⟨Or.inl a, by linarith, by linarith, by linarith, by linarith⟩

end
end Thirty

#print axioms Thirty.twin_ratio
#print axioms Thirty.plus_root
#print axioms Thirty.two_polynomials
#print axioms Thirty.thirty_iff
#print axioms Thirty.edges_iff
