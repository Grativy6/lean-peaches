import StripeInterpolation
import StripeTable
import Arrival

namespace Stripes
open Window.Settling Window.Roots

/-- The set on the left is the original workshop root census. -/
theorem census_eq (k : ℕ) : places k = points (segment k k) := by
  have ev (i : ℕ) (le : i ≤ k) :
      (cleared k).eval (i:ℤ) = (k.factorial:ℤ) * 2^i := by
    rw [cleared_at,Window.K.saturated _ _ le]
    push_cast
    rfl
  exact (same_points k (cleared k) (cleared_degree k).2.le ev).symm

theorem four_missing : (places 1082027908414798).card + 4 ≤ 1082027908414798 := by
  rw [census_eq]
  exact four_missing_segment

theorem places_of_gap {k g : ℕ} (h : g ≤ gap (segment k k)) :
    (places k).card + g ≤ k := by
  rw [census_eq]
  have le := (ordinary_bound _).trans (segment_degree k k)
  have capacity := count_bound (segment k k)
  unfold gap at h
  omega

/-- Two separate losses persist throughout this whole binary class. -/
theorem four_missing_class {k : ℕ} (h : k % 2^53 = 1082027908414798) :
    (places k).card + 4 ≤ k :=
  places_of_gap (two_classes h)

/-- Any one of the 21 rows certifies at least two missing places. -/
theorem table_bound {k : ℕ} (h : covered k) : (places k).card + 2 ≤ k :=
  places_of_gap (covered_gap h)

/-- A whole family of failures of the two-stripe guess. -/
theorem outside {k : ℕ} (h : k % 4096 = 29) :
    k % 32 ≠ 14 ∧ k % 32 ≠ 27 ∧ (places k).card + 2 ≤ k := by
  have rem : k % 32 = 29 := by
    rw [← Nat.mod_mod_of_dvd k (by decide : 32 ∣ 4096),h]
  refine ⟨by omega,by omega,table_bound ?_⟩
  refine List.any_eq_true.mpr ⟨⟨29,12,18,12,21,36,36,37⟩,?_,?_⟩
  · simp [table]
  · exact beq_iff_eq.mpr h

end Stripes
