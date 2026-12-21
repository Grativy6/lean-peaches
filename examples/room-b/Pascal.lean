import Bit

/- Everything in this file follows from Pascal addition. The row
   length is the recorded gap count. There is no arithmetic oracle. -/
namespace Pascal

theorem pair (n k : ℕ) :
    (2*n).choose (2*k) % 2 = n.choose k % 2 ∧ (2*n).choose (2*k+1) % 2 = 0 := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [Nat.choose,Nat.mul_succ]
  | succ n ih =>
    rw [Nat.mul_succ 2 n]
    cases k with
    | zero =>
      have q := ih 0
      simp only [Nat.mul_zero] at q ⊢
      simp [Nat.choose_one_right]
    | succ k =>
      obtain ⟨a,b⟩ := ih k
      obtain ⟨c,d⟩ := ih (k+1)
      rw [Nat.mul_succ 2 k] at c d ⊢
      simp only [Nat.choose_succ_succ]
      simp only [Nat.succ_eq_add_one] at *
      rw [show 2*k+2=2*k+1+1 by rfl] at c d ⊢
      omega

def middle (n : ℕ) := ∀ k, 0<k → k<n → Even (n.choose k)

theorem double (n : ℕ) : middle (2*n) ↔ middle n := by
  constructor
  · intro h k p q
    rw [Nat.even_iff,← (pair n k).1]
    exact Nat.even_iff.mp (h _ (by omega) (by omega))
  intro h k p q
  obtain ⟨i,rfl|rfl⟩ := Nat.even_or_odd' k
  · rw [Nat.even_iff,(pair n i).1]
    exact Nat.even_iff.mp (h i (by omega) (by omega))
  exact Nat.even_iff.mpr (pair n i).2

theorem boundary {n : ℕ} (pos : 0<n) : middle n ↔ ∃ j : ℕ, n=2^j := by
  constructor
  · induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro ok
      by_cases single : n=1
      · exact ⟨0,by simp [single]⟩
      have e := ok 1 (by decide) (by omega)
      rw [Nat.choose_one_right] at e
      obtain ⟨i,t⟩ := e
      rw [← two_mul] at t
      rw [t,double] at ok
      obtain ⟨k,s⟩ := ih i (by omega) (by omega) ok
      exact ⟨k+1,by rw [t,s,pow_succ']⟩
  rintro ⟨j,rfl⟩
  clear pos
  induction j with
  | zero => intro k p q;simp at q;omega
  | succ j ih => rw [pow_succ',double];exact ih

theorem previous (n : ℕ) :
    (∀ k, k≤n → Odd (n.choose k)) ↔ middle (n+1) := by
  simp only [← Nat.not_even_iff_odd,Nat.even_iff,middle]
  constructor
  · rintro h (_|k) low high
    · omega
    have u := h k (by omega)
    have v := h (k+1) (by omega)
    rw [Nat.choose_succ_succ,Nat.succ_eq_add_one]
    omega
  intro h k
  induction k with
  | zero => simp
  | succ k ih =>
    intro le
    have v := h (k+1) (by omega) (by omega)
    rw [Nat.choose_succ_succ,Nat.succ_eq_add_one] at v
    have := ih (by omega)
    omega

end Pascal
