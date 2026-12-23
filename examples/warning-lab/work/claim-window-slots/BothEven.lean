import CountingSlots
import MillionBits
import Sieve18
namespace Window.Slots
set_option exponentiation.threshold 1200000
open Window.K Window.Warning Window.Rung Window.Difference Window.Samples Window.Census Finset

theorem census16 : forest 16 1 0 = some 16 := by decide +kernel

theorem table16 : Table 16 1 (seeds 16 1).toFinset := by
  apply from_search (by decide) census16
  · decide +kernel
  · unfold Apart
    decide +kernel

theorem table18 : Table 18 12 (seeds 18 12).toFinset := by
  apply from_search (by decide) census18
  · rw [points]
    decide +kernel
  · rw [points]
    unfold Apart
    decide +kernel

theorem pay16 : Paid 16 1 58553 := by constructor <;> decide +kernel

theorem pay18 : Paid 18 12 69328 := by constructor <;> decide +kernel

theorem beyond16 (n : ℕ) (h : Extra n 16) (ne : n≠33) : 58553 ≤ n.log2 := by
  have := (power_iff _ _).mp h
  apply (Nat.le_log2 (by omega : n≠0)).mpr
  apply le_trans (Nat.pow_le_pow_right (by decide) (by decide : 58553≤1048572))
  exact le_of_not_gt fun lo => ne ((million_bits _ lo).mp h)

theorem beyond18 (n : ℕ) (h : Extra n 18) (ne : n≠37) : 69328 ≤ n.log2 := by
  have := (power_iff _ _).mp h
  apply (Nat.le_log2 (by omega : n≠0)).mpr
  apply le_trans (Nat.pow_le_pow_right (by decide) (by decide : 69328≤1048578))
  exact le_of_not_gt fun lo => ne ((eighteen_million _ lo).mp h)

theorem sixteen (rows : Finset ℕ) (all : ∀ n∈rows, Extra n 16) : rows.card≤33 :=
  total_bound (by decide) table16 pay16 beyond16 rows all

theorem eighteen (rows : Finset ℕ) (all : ∀ n∈rows, Extra n 18) : rows.card≤37 :=
  total_bound (by decide) table18 pay18 beyond18 rows all

end Window.Slots
