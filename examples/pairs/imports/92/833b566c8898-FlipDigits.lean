import ShiftError
import Mathlib.Data.Nat.Choose.Lucas

/- Test the next digit from the two binary labels alone. -/
namespace FlipDigits
open Window.K Window.Samples ShiftError

def digit (n j : ℕ) := n / 2^j % 2
def contains (n k : ℕ) := ∀ j, digit k j ≤ digit n j

theorem bit_step (n j : ℕ) : digit n (j+1)=digit (n/2) j := by
  unfold digit
  rw [Nat.div_div_eq_div_mul,pow_succ']

theorem split (n k : ℕ) : contains n k ↔ k%2≤n%2 ∧ contains (n/2) (k/2) := by
  constructor
  · intro h
    exact ⟨by simpa [digit] using h 0,fun j => by rw [←bit_step,←bit_step];exact h (j+1)⟩
  · rintro ⟨a,c⟩ (_|j)
    · simpa [digit] using a
    · rw [bit_step,bit_step]
      exact c j

theorem choose_step (n k : ℕ) :
    n.choose k % 2 = 1 ↔ k%2≤n%2 ∧ (n/2).choose (k/2) % 2 = 1 := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n:=n) (k:=k) (p:=2)
  unfold Nat.ModEq at h
  rw [h]
  rcases Nat.mod_two_eq_zero_or_one n with a|a <;>
    rcases Nat.mod_two_eq_zero_or_one k with c|c <;>
    rw [a,c] <;> norm_num

theorem binomial (n k : ℕ) : n.choose k%2=1 ↔ contains n k := by
  induction k using Nat.strongRecOn generalizing n with
  | ind k ih =>
    by_cases small : k=0
    · subst k
      simp [contains,digit]
    rw [choose_step,split,ih (k/2) (by omega)]

theorem ordinary (n k : ℕ) : choose n k=n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => rw [choose,Nat.choose_succ_succ,ih,ih]

theorem last (n k : ℕ) : ways (n+1) k % 2=n.choose k % 2 := by
  cases k with
  | zero => simp [zero_limit]
  | succ k =>
    rw [ways,increment,ordinary]
    omega

theorem marker_iff (m k n : ℕ) :
    marker m k n%2=1 ↔ contains (n+2^m-1) (k-2^(m+1)) := by
  unfold marker
  have x := Nat.two_pow_pos m
  let r := k-2^(m+1)
  let y := n+2^m-1
  exact Iff.trans (by rw [←show y+1=n+2^m by unfold y;omega,last]) (binomial y r)

theorem flips (m a k n t u : ℕ) (lo : 2^(m+1)≤k) (hi : k < 2*2^(m+1)) :
    (¬ forecast k n (stride (m+1) a*(2*u+1)) t ≡
       ways (n+stride (m+1) a*(2*u+1)*t) k [MOD 2^(2*a+3)]) ↔
    2 ≤ t%4 ∧ contains (n+2^m-1) (k-2^(m+1)) := by
  rw [same_iff _ _ _ _ _ _ lo hi,←marker_iff]
  omega

end FlipDigits
