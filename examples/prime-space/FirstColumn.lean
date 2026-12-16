import Strips
import Exchange

/-! The first column divisible by a given prime, including the sentinel
n+1 if no binomial coefficient in the row is divisible. -/
namespace PrimeWorkshop.Frontier

def first (p n : ℕ) : ℕ :=
  if h : 2 ≤ p ∧ n%p+1 = p then p * first p (n/p) else n%p+1
termination_by n
decreasing_by
  have := Nat.mod_le n p
  exact Nat.div_lt_self (by omega) h.1

variable {p n i : ℕ}

theorem first_char (pr : p.Prime) (n : ℕ) :
    p ∣ n.choose (first p n) ∧ ∀ i, p ∣ n.choose i → first p n ≤ i := by
  have two := pr.two_le
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [first]
    split
    · rename_i carry
      have dec : n/p < n := Nat.div_lt_self (by have := Nat.mod_le n p;omega) two
      obtain ⟨hit,low⟩ := ih _ dec
      constructor
      · by_contra pass
        have d := ((lucas_step pr).mp pass).2
        rw [Nat.mul_div_cancel_left _ pr.pos] at d
        exact d hit
      intro j divides
      have h : p ∣ (n/p).choose (j/p) := by
        by_contra fail
        exact (lucas_step pr).mpr ⟨by have := Nat.mod_lt j pr.pos;omega,fail⟩ divides
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le pr.pos).mp (low _ h)
    · rename_i stop
      have lt : n%p+1 < p := by have := Nat.mod_lt n pr.pos;omega
      constructor
      · by_contra miss
        have le := ((lucas_step pr).mp miss).1
        rw [Nat.mod_eq_of_lt lt] at le
        omega
      intro j divides
      by_contra! bad
      have sm : j < p := by omega
      apply (lucas_step pr).mpr _ divides
      rw [Nat.mod_eq_of_lt sm,Nat.div_eq_of_lt sm,Nat.choose_zero_right]
      exact ⟨by omega,pr.not_dvd_one⟩

theorem first_isLeast (pr : p.Prime) (n : ℕ) :
    IsLeast {i | p ∣ Nat.choose n i} (first p n) :=
  ⟨(first_char pr n).1,fun i hi => (first_char pr n).2 i hi⟩

theorem first_pos (pr : p.Prime) (n : ℕ) : 0 < first p n := by
  have h := (first_char pr n).1
  by_contra! he
  rw [show first p n = 0 by omega,Nat.choose_zero_right] at h
  exact pr.not_dvd_one h

theorem first_floor (pr : p.Prime) (n : ℕ) : n%p+1 ≤ first p n := by
  rw [first]
  split
  · rename_i carry
    rw [carry.2]
    simpa using Nat.mul_le_mul_left p (show 1 ≤ first p (n/p) from first_pos pr _)
  exact le_rfl

end PrimeWorkshop.Frontier
