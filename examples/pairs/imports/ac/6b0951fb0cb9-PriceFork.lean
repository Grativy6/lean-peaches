import ForkReality

namespace ForkRead
open Stripes Stripes.View Stripes.Density Window.Settling

/-- Arithmetic template. Any positive modulus m separates the positions
    0 ≤ 2j < t together with t itself precisely when m exceeds t. -/
def slot (t j : ℕ) := j=t ∨ 2*j<t

theorem alias_under (t m : ℕ) (M : 0<m) (lo : m≤t) :
    2*(t%m)<t := by
  have h : t%m < m := Nat.mod_lt t M
  have one : 1≤t/m := (Nat.le_div_iff_mul_le M).mpr (by simpa)
  have paid := Nat.mul_le_mul_left m one
  have total := Nat.mod_add_div t m
  omega

theorem width_rule (t m : ℕ) (M : 0<m) :
    (∀ i j, slot t i → slot t j → i%m=j%m → i=j) ↔ t<m := by
  constructor
  · intro H
    by_contra! lo
    have e := H (t%m) t (.inr (alias_under t m M lo)) (.inl rfl) (Nat.mod_mod t m)
    have := Nat.mod_lt t M
    omega
  · intro T i j a b eq
    unfold slot at a b
    rwa [Nat.mod_eq_of_lt (by omega : i<m),Nat.mod_eq_of_lt (by omega : j<m)] at eq

def occupied (t j : ℕ) := j<8 ∧ 0<roots (input t) (address j) 50
theorem roster (t j : ℕ) (T : t<8) : occupied t j ↔ slot t j := by
  by_cases J : j<8
  · rw [occupied,actual t j T J,slot];split <;> omega
  · unfold occupied slot
    omega

theorem exact_price (t w : ℕ) (T : t<8) :
    (∀ i j, occupied t i → occupied t j → i%2^w=j%2^w → i=j) ↔ t<2^w := by
  simp only [roster t _ T]
  exact width_rule t _ (Nat.two_pow_pos _)

theorem boxes (t : ℕ) (T : t<8) :
    roots (input t) A 48=left t ∧ roots (input t) R 48=right t := by
  obtain ⟨l,r⟩ := observed t T
  exact ⟨l.trans (numbers t).2.1.symm,r.trans (numbers t).2.2.symm⟩

theorem threshold (t u : ℕ) (lt : t<u) (high : u<8) :
    (roots (input t) A 48=roots (input u) R 48 ∧
     roots (input t) R 48=roots (input u) A 48) ↔ t=3 ∧ u=4 := by
  obtain ⟨a,b⟩ := boxes t (lt.trans high)
  obtain ⟨c,d⟩ := boxes u high
  rw [a,b,c,d,forgotten t u lt]
  omega

end ForkRead
