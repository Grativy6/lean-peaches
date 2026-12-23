import InTheDigits
namespace Window.EvenRoot
open Window.Turn Window.K

theorem apart {a y : ℤ} (ap : 0<a) (yp : 0<y) (ne : a^2≠y^2) :
    y < |a^2-y^2| := by
  have ab : a ≠ y := fun h => ne (congrArg (· ^ 2) h)
  have l : 1≤|a-y| := by have := abs_pos.mpr (sub_ne_zero.mpr ab);omega
  rw [sq_sub_sq,abs_mul,abs_of_pos (add_pos ap yp)]
  have v := mul_le_mul_of_nonneg_left l (add_pos ap yp).le
  simpa using lt_of_lt_of_le (by simpa using ap : y<(a+y)*1) v

def Perfect (m j : ℕ) := ∃ a : ℕ, seedBase m*2^j=a^2

theorem imperfect {m n j s d : ℕ} (pos : 0<m) (h : ways n (2*m)=2^(j+2*s))
    (large : size m d≤shift (2*m) n) : ¬Perfect m j := by
  rintro ⟨a,square⟩
  have A : (0:ℤ)<a := by
    have base : 0<seedBase m*2^j := by unfold seedBase;positivity
    rw [square] at base
    suffices 0<a by exact_mod_cast this
    by_contra! z
    simp [Nat.eq_zero_of_le_zero z] at base
  let x := shift (2*m) n
  obtain ⟨xp,paid,sl,_⟩ := ready pos large
  have yp : 0<H m x := lt_of_lt_of_le (pow_pos (by omega) m) (main_term pos xp paid)
  have eq : (R m x:ℤ)=((a:ℤ)*2^s)^2-H m x^2 := by
    have y := amount 0 h
    rw [target,pow_add,pow_zero,one_pow,mul_one,←mul_assoc,square,
      mul_comm 2 s,pow_mul] at y
    push_cast at y
    unfold x
    linear_combination -y
  have nz : R m x≠0 := by
    obtain ⟨l,r⟩ := sign pos xp sl
    rcases lt_or_gt_of_ne (first_error pos) with h|h
    · exact ((r.mpr h).ne)
    · exact ((l.mpr h).ne')
  rw [eq] at nz
  have u := apart (by positivity : 0 < (a:ℤ)*2^s) yp (sub_ne_zero.mp nz)
  rw [←eq] at u
  have v : |R m x| ≤ (2:ℤ)^d*|R m x| :=
    le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by decide))
  exact u.not_ge (v.trans (precision_paid pos large))

end Window.EvenRoot
