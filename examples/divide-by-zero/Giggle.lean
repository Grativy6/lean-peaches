-- No imports. Lean's usual natural-number division.
namespace Giggle

theorem i_divided_by_zero : (17 : Nat) / 0 = 0 := rfl

theorem one_receipt_two_histories :
    (17 : Nat) / 0 = 137 / 0 ∧ (17 : Nat) ≠ 137 := by
  exact ⟨rfl, by decide⟩

theorem every_numerator (n : Nat) : n / 0 = 0 := Nat.div_zero n

theorem no_undo : ¬ ∃ n : Nat, n * 0 = 17 := by simp

end Giggle

#print Giggle.i_divided_by_zero
#print axioms Giggle.i_divided_by_zero
#check Giggle.one_receipt_two_histories
#print axioms Giggle.one_receipt_two_histories
#check Giggle.no_undo
