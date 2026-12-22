import Endpoint
import Endpoint6
import Depth8
import FiveReads
import SevenReads
import Sweep
import NineReads

/- Workshop 34. One formal statement for the ten allowance columns.
   The imported modules are assembled in a temporary directory by check.py. -/
namespace Window.Warning
open Window.K

def listed (n k : ℕ) : Prop :=
  match k with
  | 0 => 0 < n
  | 1 => ∃ b : ℕ, 2 ≤ b ∧ n+1 = 2^b
  | 2 => n = 5 ∨ n = 90
  | 3 => n = 7 ∨ n = 23
  | _ => n = 2*k+1

theorem warning_map (n k : ℕ) (limit : k ≤ 9) :
    Extra n k ↔ listed n k := by
  interval_cases k
  · exact zero_iff n
  · exact one_iff n
  · exact two_iff n
  · exact three_iff n
  · exact four_iff n
  · exact five_iff n
  · exact six_iff n
  · exact seven_iff n
  · exact eight_iff n
  · exact nine_iff n

theorem halfway_exceptions (n k : ℕ) (lo : 2 ≤ k) (hi : k ≤ 9) :
    Extra n k ↔ n = 2*k+1 ∨ (k=2 ∧ n=90) ∨ (k=3 ∧ n=23) := by
  rw [warning_map n k hi]
  interval_cases k <;> norm_num [listed]

theorem binomial_map (n k : ℕ) (limit : k ≤ 9) :
    (k < n ∧ ∃ b : ℕ, (∑ i ∈ Finset.range (k+1), n.choose i) = 2^b) ↔
    listed n k := by
  rw [← warning_map n k limit, power_iff, standard_count]

-- In particular the classification is about the actual sender/reader
-- contract. At the original minimum width the guard fails exactly here.
theorem guard_fails_iff (n k : ℕ) (limit : k ≤ 9) :
    ¬ Adequate n k true (width (size n k false)) ↔ listed n k := by
  rw [exact_bits, ← warning_map n k limit, Extra, warning_cost]
  have e : size n k false = ways n k := by simp [size]
  rw [e]
  split <;> omega

#print axioms warning_map
#print axioms halfway_exceptions
#print axioms binomial_map
#print axioms guard_fails_iff
end Window.Warning
