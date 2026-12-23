import SquareMass
noncomputable section
namespace Window.Beyond.Filtering
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

theorem reciprocal_lower (u : ℕ) :
    (u:ℚ) ≤ 2*∑ i∈Ico (1:ℕ) (2^u), (1:ℚ)/i := by
  induction u with
  | zero => simp
  | succ u ih =>
    have pos := Nat.two_pow_pos u
    have big := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_succ u)
    rw [←sum_Ico_consecutive (fun j:ℕ => (1:ℚ)/j) pos big,mul_add,Nat.cast_succ]
    apply add_le_add ih
    have cmp : (∑ _i∈Ico ((2:ℕ)^u) (2^(u+1)), (1:ℚ)/((2:ℕ)^(u+1):ℕ)) ≤
        ∑ i∈Ico ((2:ℕ)^u) (2^(u+1)), (1:ℚ)/i := by
      apply sum_le_sum
      intro i hi
      obtain ⟨le,lt⟩ := mem_Ico.mp hi
      exact one_div_le_one_div_of_le (by exact_mod_cast (pos.trans_le le))
        (by exact_mod_cast lt.le)
    apply le_trans _ (mul_le_mul_of_nonneg_left cmp (by norm_num))
    rw [sum_const,Nat.card_Ico,show 2^(u+1)-2^u=2^u by rw [pow_succ];omega,nsmul_eq_mul]
    push_cast
    rw [pow_succ]
    apply le_of_eq
    field_simp

theorem reciprocal_upper (u : ℕ) :
    (∑ i∈Icc (1:ℕ) (2^u),(1:ℚ)/i) ≤ u+1 := by
  have a (i : ℕ) : (∑ j∈Ico (1:ℕ) (2^i),(1:ℚ)/j) ≤ i := by
    induction i with
    | zero => simp
    | succ v ih =>
      have pos := Nat.two_pow_pos v
      have big := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_succ v)
      rw [←sum_Ico_consecutive (fun j:ℕ => (1:ℚ)/j) pos big,Nat.cast_succ]
      apply add_le_add ih
      calc
        _ ≤ ∑ _j∈Ico ((2:ℕ)^v) (2^(v+1)), (1:ℚ)/((2:ℕ)^v:ℕ) := by
          apply sum_le_sum
          intro j hj
          exact one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast (mem_Ico.mp hj).1)
        _ = 1 := by
          rw [sum_const,Nat.card_Ico,show 2^(v+1)-2^v=2^v by rw [pow_succ];omega,nsmul_eq_mul]
          field_simp
  have sub : Icc (1:ℕ) (2^u) ⊆ Ico (1:ℕ) (2^(u+1)) := by
    intro j hj
    obtain ⟨le,lo⟩ := mem_Icc.mp hj
    exact mem_Ico.mpr ⟨le,lo.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))⟩
  exact (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans
    (by simpa only [Nat.cast_succ] using a (u+1))

theorem funded (R : ℕ) : (R:ℚ)≤mass (2^(4*R)) := by
  have inc : Ico (1:ℕ) (2^(4*R)) ⊆ Icc (1:ℕ) (2^(4*R)) := Ico_subset_Icc_self
  have e := sum_le_sum_of_subset_of_nonneg (f:=fun i : ℕ => (1:ℚ)/i) inc (fun _ _ _ => by positivity)
  have h := reciprocal_lower (4*R)
  push_cast at h
  linarith [compare_mass (2^(4*R))]

end Window.Beyond.Filtering
