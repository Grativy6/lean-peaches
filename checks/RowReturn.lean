import CleanPeaches.ShiftVolume
import Mathlib.Tactic

open CleanPeaches Matrix
namespace CleanPeaches.RowReturnCheck

private abbrev O := (Int.castRingHom ℚ).range.toSubsemiring
private def r : Fin 2 → ℚ := ![2, -1]
private def v : Fin 2 → ℚ := ![6, 10]
private def v' : Fin 2 → ℚ := ![7, 12]
private def c : ℚˣ := Units.mk0 2 (by norm_num)

private theorem integral_row (j : Fin 2) : r j ∈ O := by
  fin_cases j
  · exact ⟨2, rfl⟩
  · exact ⟨-1, rfl⟩

theorem same_scalar : rowSum r v = c.val ∧ rowSum r v' = c.val := by
  norm_num [rowSum, r, v, v', c, Fin.sum_univ_two, smul_eq_mul]

theorem original_return (a : ℚ) : (∀ j, a * v j ∈ O) ↔ c.val * a ∈ O := by
  apply (all_multipliers_iff O c integral_row same_scalar.1).2 _ a
  intro j
  fin_cases j
  · exact ⟨3, by norm_num [c, v]⟩
  · exact ⟨5, by norm_num [c, v]⟩

theorem half_separates : c.val * (1/2 : ℚ) ∈ O ∧ ¬ ∀ j, (1/2 : ℚ) * v' j ∈ O := by
  refine ⟨⟨1, by norm_num [c]⟩, ?_⟩
  intro h
  obtain ⟨n, hn⟩ := h 0
  change (n : ℚ) = (1/2) * 7 at hn
  have hq : (n : ℚ) * 2 = 7 := by rw [hn]; norm_num
  have hi : n * 2 = 7 := by exact_mod_cast hq
  omega

end CleanPeaches.RowReturnCheck
#print axioms CleanPeaches.RowReturnCheck.half_separates
