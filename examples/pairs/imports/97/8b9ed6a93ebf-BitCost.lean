import ReadTotal

namespace OneCount

theorem pop_even (x : ℕ) : pop (2*x)=pop x := by simp [pop]
theorem pop_odd (x : ℕ) : pop (2*x+1)=pop x+1 := by simp [pop]
theorem pop_one (n : ℕ) : pop (2^n)=1 := by simp [pop]

theorem pop_step (x : ℕ) : pop (x+1) ≤ pop x+1 := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rcases Nat.even_or_odd x with h|h
    · obtain ⟨j,rfl⟩ := h
      rw [←two_mul,pop_odd,pop_even]
    · obtain ⟨j,rfl⟩ := h
      have := ih j (by omega)
      rw [show 2*j+1+1=2*(j+1) by omega,pop_even,pop_odd]
      omega

theorem pop_before (n : ℕ) : pop (2^n-1)=n := by
  induction n with
  | zero => simp [pop]
  | succ n ih =>
    have a : 0 < 2^n := by positivity
    rw [pow_succ,show 2^n*2-1=2*(2^n-1)+1 by omega,pop_odd,ih]

theorem zero_mod {e : ℕ} (h : 2 ≤ e) : 2^e%4 = 0 ∧ 4 ≤ 2^e := by
  have lo := Nat.pow_le_pow_right (by decide : 0 < 2) h
  exact ⟨Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 h),lo⟩

theorem single_tail {x : ℕ} (h : x%4=1) : pop x = pop (x-1)+1 := by
  rw [show x=2*(x/2)+1 by omega]
  simp [pop_odd,pop_even]

theorem long_carry {x : ℕ} (h : x%8=1) (hi : 1 < x) :
    pop (x-1)+2 ≤ pop (x-2) := by
  let a := x/8-1
  have p : x-2 = 2*(2*(2*a+1)+1)+1 := by unfold a;omega
  have q : x-1 = 2*(2*(2*(a+1))) := by unfold a;omega
  rw [p,q,pop_even,pop_even,pop_even,pop_odd,pop_odd,pop_odd]
  have := pop_step a
  omega

theorem short_carry {x : ℕ} (h : x%8=5) : pop (x-2) = pop x := by
  let a := x/8
  have p : x-2 = 2*(2*(2*a)+1)+1 := by unfold a;omega
  have q : x = 2*(2*(2*a+1))+1 := by unfold a;omega
  have top : pop x = pop a + 1 + 1 := by
    conv => lhs;rw [q,pop_odd,pop_even,pop_odd]
  rw [p,top,pop_odd,pop_odd,pop_even]

-- Three ordinary counts from the central part of the lower half.
def separated (r a b c : ℕ) :=
  (a+2*r < b ∨ b+2*r < a) ∧ (a+2*r < c ∨ c+2*r < a) ∧
  (b+2*r < c ∨ c+2*r < b)

theorem middle (r x : ℕ) (h : 1 < x) :
    separated r (pop (offset x)) (pop (x-1)) (pop x) ↔ r = 0 ∧ x%8=1 := by
  unfold offset separated
  split
  · omega
  split
  · rename_i _ rem
    have tail := single_tail rem
    by_cases a : x%8=1
    · have := long_carry a h
      omega
    · have := short_carry (x:=x) (by omega)
      omega
  · omega
end OneCount
