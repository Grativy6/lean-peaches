import ToCount
namespace Window.Turn

-- All arithmetic is integral. Multiplying by six covers the
-- denominators in the symmetric products of the offsets.
theorem linear_factor (k j : ℕ) :
    falling k j 1 = (j:ℤ)*((k:ℤ)-j-2) := by
  induction j with
  | zero => simp [falling]
  | succ j ih =>
    rw [falling,first_falling,ih,offset]
    push_cast
    ring

theorem second_factor (k j : ℕ) :
    6*falling k j 2 =
      (j:ℤ)*(j-1:ℤ)*(3*((k:ℤ)-j-2)^2-(j+1:ℤ)) := by
  induction j with
  | zero => simp [falling]
  | succ j ih =>
    rw [falling,mul_add,ih,linear_factor,offset]
    push_cast
    ring

theorem third_factor (k j : ℕ) :
    6*falling k j 3 =
      (j:ℤ)*(j-1:ℤ)*(j-2:ℤ)*(((k:ℤ)-j-2)^3-(j+1:ℤ)*((k:ℤ)-j-2)) := by
  induction j with
  | zero => simp [falling]
  | succ j ih =>
    rw [falling,mul_add,ih,mul_left_comm 6,second_factor,offset]
    push_cast
    ring

theorem linear_term (k j : ℕ) : terms k j 1=(j:ℤ)*((k:ℤ)-j) := by
  cases j with
  | zero => simp [terms]
  | succ j =>
    rw [terms,linear_factor,first_term]
    push_cast
    ring

theorem second_term (k j : ℕ) :
    6*terms k j 2=(j:ℤ)*(j-1:ℤ)*(3*((k:ℤ)-j)^2+23-j) := by
  cases j with
  | zero => simp [terms]
  | succ j =>
    rw [terms,mul_add,second_factor,linear_term]
    push_cast
    ring

theorem third_term (k j : ℕ) :
    6*terms k j 3=
      (j:ℤ)*(j-1:ℤ)*(j-2:ℤ)*(((k:ℤ)-j)^3+(23-j:ℤ)*((k:ℤ)-j)+48) := by
  cases j with
  | zero => simp [terms]
  | succ j =>
    rw [terms,mul_add,third_factor,mul_left_comm 6,second_term]
    push_cast
    ring

theorem head (k : ℕ) : coeff k 0=1 := first_term _ _

theorem absent (k : ℕ) : coeff k 1=0 := by
  rw [coeff,linear_term]
  ring

theorem turn (k : ℕ) : 6*coeff k 2=(k:ℤ)*(k-1:ℤ)*(23-k:ℤ) := by
  rw [coeff,second_term]
  ring

theorem next (k : ℕ) : coeff k 3=8*(k:ℤ)*(k-1:ℤ)*(k-2:ℤ) := by
  rw [coeff]
  apply mul_left_cancel₀ (by decide : (6:ℤ)≠0)
  rw [third_term]
  ring

end Window.Turn
