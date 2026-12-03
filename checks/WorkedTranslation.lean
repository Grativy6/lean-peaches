module

import CleanPeaches.Translation
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! Independently computed case tickets for the public exact reader. A later user changes
the question or the input once more; these declarations concern the initial ticket only. -/
open CleanPeaches CleanPeaches.IntegerRow

namespace HandoffCheck

theorem row_counter :
    rowSum (![2,-1] : Fin 2 → ℤ) (![8,13] : Fin 2 → ℤ) = 3 ∧
    ¬Returns 3 (![8,13] : Fin 2 → ℤ) ∧ probe 3 8 = 1/3 ∧
      probe 3 8 * 8 = 8/3 ∧ probe 3 8 * 13 = 13/3 := by
  refine ⟨by norm_num [rowSum, Fin.sum_univ_two, zsmul_eq_mul], ?_, by norm_num [probe], by norm_num [probe], by norm_num [probe]⟩
  rw [returns_iff]
  intro h
  simpa using h (0 : Fin 2)

theorem row_exact :
    rowSum (![1,-1] : Fin 2 → ℤ) (![15,10] : Fin 2 → ℤ) = 5 ∧
    Returns 5 (![15,10] : Fin 2 → ℤ) ∧
      (1/5 : ℚ) * 15 = 3 ∧ (1/5 : ℚ) * 10 = 2 := by
  refine ⟨by norm_num [rowSum, Fin.sum_univ_two, zsmul_eq_mul], ?_, by norm_num, by norm_num⟩
  rw [returns_iff]
  intro i
  fin_cases i <;> decide

theorem two_empty_tests : Returns 0 (fun z : Empty ↦ z.elim) ∧
    Returns 0 (fun _ : Unit ↦ (0 : ℤ)) := by
  simp [returns_iff]

theorem cancelled_row :
    rowSum (![1,-2] : Fin 2 → ℤ) (![12,6] : Fin 2 → ℤ) = 0 ∧ probe 0 12 = 1/24 ∧
      ¬ Whole (probe 0 12 * 12) := by
  refine ⟨by norm_num [rowSum, Fin.sum_univ_two, zsmul_eq_mul],by norm_num [probe],?_⟩
  exact (separating_probe (c := (0 : ℤ)) (x := (12 : ℤ)) (by decide)).2

theorem moved_tag (old new : ℤ → ℚ) (matched : ∀ w, old w = new (w - 3))
    (measurement : old 8 = 5/2) : new 5 = 5/2 := by
  exact (show old 8 = new 5 from matched 8).symm.trans measurement

theorem missing_tag :
    ∃ old₀ old₁ : ℤ → ℕ, (∀ w ∈ ({2,7} : Set ℤ), old₀ w = old₁ w) ∧ old₀ 4 ≠ old₁ 4 :=
  Address.missing_old_slot ({2,7} : Set ℤ) (3 : ℤ) 7 (by norm_num)

theorem scale_two (unit scaled : ℚ) (known : unit = 6)
    (law : scaled = (2 : ℚ) ^ (2-1 : ℕ) * unit) : scaled = 12 := by
  rw [law,known]
  norm_num

theorem scale_one (unit scaled : ℚ) (known : unit = 8/3)
    (law : scaled = (3/2 : ℚ) ^ (1-1 : ℕ) * unit) : scaled = 8/3 := by
  simpa [law] using known

theorem ideal_three : (1/3 : ℚ)^2 = 1/9 ∧ (3 : ℚ) * (1/3)^2 = 1/3 := by norm_num

theorem ideal_two : (1/2 : ℚ)^3 = 1/8 ∧ (2 : ℚ) * (1/2)^3 = 1/4 := by norm_num

end HandoffCheck
#print axioms CleanPeaches.IntegerRow.returns_iff
#print axioms CleanPeaches.Address.old_at_new
#print axioms CleanPeaches.CorpusReceipt.bits_iff
#print axioms CleanPeaches.CorpusReceipt.return_answer
