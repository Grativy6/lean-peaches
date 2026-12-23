import JetParity
namespace Window.Scale
open Finset Window.Turn Window.EvenRoot

theorem factorial_step {i m : ℕ} (gap : i+2≤m) :
    (2:ℤ)*i.factorial ∣ (m.factorial:ℤ) := by
  have h : 2*i.factorial ∣ (i+2).factorial := by
    rw [Nat.factorial_succ,Nat.factorial_succ,←mul_assoc]
    exact mul_dvd_mul_right (by
      have : 2 ∣ i+1 ∨ 2 ∣ i+2 := by omega
      rcases this with a|a
      · exact dvd_mul_of_dvd_right a _
      · exact dvd_mul_of_dvd_left a _) _
  exact_mod_cast dvd_trans h (Nat.factorial_dvd_factorial gap)

theorem entire {m i : ℕ} (odd : m%2=1) (lo : i≤m) :
    D m ∣ (m.factorial:ℤ)*coeffRoot m i := by
  obtain ⟨a,e⟩ := scaled_parity odd i lo
  obtain ⟨w,h⟩ : (i.factorial:ℤ) ∣ (m.factorial:ℤ) := by
    exact_mod_cast Nat.factorial_dvd_factorial lo
  unfold jet at e
  exact ⟨w*(alt i+2*a),by rw [h];linear_combination w*e⟩

theorem rest_even {m i : ℕ} (odd : m%2=1) (lo : i≤m) (ne : i≠m-1) :
    2*D m ∣ (m.factorial:ℤ)*coeffRoot m i := by
  obtain ⟨a,e⟩ := scaled_parity odd i lo
  unfold jet at e
  by_cases last : i=m
  · subst i
    unfold alt at e
    rw [ite_eq_right (by omega)] at e
    exact ⟨a,by linear_combination e⟩
  obtain ⟨w,h⟩ := factorial_step (by omega : i+2≤m)
  exact ⟨w*(alt i+2*a),by rw [h];linear_combination 2*w*e⟩

theorem final_odd {m : ℕ} (odd : m%2=1) :
    2*D m ∣ (m.factorial:ℤ)*coeffRoot m (m-1)-D m := by
  obtain ⟨a,e⟩ := scaled_parity odd (m-1) (by omega)
  unfold jet alt at e
  rw [ite_eq_left (by omega)] at e
  have f : (m.factorial:ℤ)=m*((m-1).factorial:ℤ) := by
    cases m with
    | zero => omega
    | succ m => simp [Nat.factorial_succ]
  obtain ⟨v,ev⟩ : Odd (m:ℤ) := Int.odd_iff.mpr (by omega)
  exact ⟨m*a+v,by rw [f];linear_combination (m:ℤ)*e+D m*ev⟩

-- In the descending convention the next-to-last slot multiplies X.
theorem parity_value {m : ℕ} (odd : m%2=1) (x : ℤ) :
    2*D m ∣ (m.factorial:ℤ)*H m x-D m*x := by
  have mem : m-1 ∈ range (m+1) := mem_range.mpr (by omega)
  rw [H,form,←sum_erase_add _ _ mem,mul_add,add_sub_assoc]
  apply dvd_add
  · rw [mul_sum]
    apply Finset.dvd_sum
    intro i it
    have lo := mem_range.mp (mem_of_mem_erase it)
    rw [←mul_assoc]
    exact dvd_mul_of_dvd_left (rest_even odd (by omega) (mem_erase.mp it).1) _
  · rw [show m-(m-1)=1 by omega,pow_one,←mul_assoc,←sub_mul]
    exact dvd_mul_of_dvd_left (final_odd odd) _

theorem odd_on_grid {m : ℕ} {x : ℤ} (odd : m%2=1) (xo : Odd x) :
    ∃ a : ℤ, Odd a ∧ (m.factorial:ℤ)*H m x=D m*a := by
  obtain ⟨z,g⟩ := parity_value odd x
  exact ⟨x+2*z,Int.odd_iff.mpr (by rw [Int.odd_iff] at xo;omega),by linear_combination g⟩

end Window.Scale
