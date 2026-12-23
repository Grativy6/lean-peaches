import NoSingle
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

namespace Stripes.Parity

/-- These are hypotheses, not a claim that a numerical table has
    been checked by Lean. S is the last minimal moment, denoted L
    in the article. P is the original integral polynomial. -/
structure Evidence (P : Polynomial ℤ) (k : ℕ) (S : ℕ → ℕ → ℕ) : Prop where
  initial : S 0 0 = 0
  balance : ∀ a d : ℕ, a < 2^d →
    degree2 (onDisk a d P) + S a (d+1) + S (a+2^d) (d+1) =
    degree2 (onDisk a (d+1) P) + degree2 (onDisk (a+2^d) (d+1) P) + 1 + S a d
  small : ∀ a d : ℕ, a < 2^d → S a d = 0 → a ≤ k ∧ a ≤ d*(Nat.log 2 a + 1)
  shallow : ∀ a d : ℕ, a < 2^d → d < 6 →
    1 + S a d = S a (d+1) + S (a+2^d) (d+1)
  triple : ∀ a d : ℕ, a < 2^d → a < 2^72 → d < 80 → S a d = 3 →
    0 < S a (d+1) ∧ 0 < S (a+2^d) (d+1)
  terminal : ∀ a : ℕ, a < 2^72 → S a 80 ≤ 2

theorem large_centre {a d : ℕ} (size : 2^72 ≤ a) (depth : d ≤ 2^64) :
    (d+1)*(Nat.log 2 a+1) < a := by
  have big (m : ℕ) (le : 72 ≤ m) : (2^64+1)*(m+1) < 2^m := by
    induction m,le using Nat.le_induction with
    | base => decide
    | succ n _ ih =>
      rw [pow_succ]
      omega
  have nz : a ≠ 0 := by omega
  have bits := (Nat.le_log_iff_pow_le (by decide : 1<2) nz).mpr size
  exact (Nat.mul_le_mul_right _ (Nat.succ_le_succ depth)).trans_lt
    ((big _ bits).trans_le (Nat.pow_log_le_self _ nz))

theorem square_limit {d : ℕ} (lo : 6 ≤ d) : (d+1)*(d+1) < 2^d := by
  induction d,lo using Nat.le_induction with
  | base => decide
  | succ n h ih =>
    rw [pow_succ]
    nlinarith

namespace Evidence
variable {S : ℕ → ℕ → ℕ} {P : Polynomial ℤ} {k a d : ℕ}

theorem right (e : Evidence P k S) (low : a < 2^d) (tall : 6 ≤ d) :
    0 < S (a+2^d) (d+1) := by
  by_contra! eq
  have bound : a + 2^d < 2^(d+1) := by rw [pow_succ];omega
  have h := (e.small _ _ bound (Nat.eq_zero_of_le_zero eq)).2
  have le := Nat.log_lt_of_lt_pow (by omega : a+2^d ≠ 0) bound
  have impossible := h.trans_lt ((Nat.mul_le_mul_left _ le).trans_lt (square_limit tall))
  omega

theorem outside (e : Evidence P k S) (low : a < 2^d) (large : 2^72 ≤ a)
    (within : k < 2^72 ∨ d ≤ 2^64) : 0 < S a (d+1) := by
  by_contra! eq
  have bound : a < 2^(d+1) := by rw [pow_succ];omega
  obtain ⟨le,small⟩ := e.small _ _ bound (Nat.eq_zero_of_le_zero eq)
  rcases within with size|depth
  · omega
  · exact (large_centre large depth).not_ge small

theorem flow (e : Evidence P k S) (low : a < 2^d) :
    S a (d+1) + S (a+2^d) (d+1) ≤ 1 + S a d := by
  have h := e.balance a d low
  have le := split P a d
  omega

theorem after_end (e : Evidence P k S) (a : ℕ) (small : a < 2^72)
    (late : 80 ≤ d) : S a d ≤ 2 := by
  induction d,late using Nat.le_induction with
  | base => exact e.terminal a small
  | succ n le ih =>
    have low := small.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 72 ≤ n))
    have flow := e.flow low
    have right := e.right low (by omega)
    omega

theorem both (e : Evidence P k S) (low : a < 2^d)
    (within : k < 2^72 ∨ d ≤ 2^64) (three : S a d = 3) :
    0 < S a (d+1) ∧ 0 < S (a+2^d) (d+1) := by
  by_cases short : a < 2^72
  · have before : d < 80 := by
      by_contra! late
      have := e.after_end a short late
      omega
    exact e.triple _ _ low short before three
  · have high : 6 ≤ d := by
      by_contra! le
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : d ≤ 72)
      omega
    exact ⟨e.outside low (by omega) within,e.right low high⟩

theorem ceiling (e : Evidence P k S) (low : a < 2^d)
    (within : k < 2^72 ∨ d ≤ 2^64) : S a d ≤ 3 := by
  induction d generalizing a with
  | zero => rw [pow_zero] at low;rw [show a=0 by omega,e.initial];decide
  | succ n ih =>
    rw [pow_succ] at low
    let b := a%2^n
    have h : b < 2^n := Nat.mod_lt _ (Nat.two_pow_pos n)
    have limit : k < 2^72 ∨ n ≤ 2^64 := by omega
    have old := ih h limit
    have cost := e.flow h
    have small : S b (n+1) ≤ 3 ∧ S (b+2^n) (n+1) ≤ 3 := by
      by_cases eq : S b n = 3
      · have := e.both h limit eq;omega
      · omega
    by_cases lo : a < 2^n
    · exact (show b=a from Nat.mod_eq_of_lt lo) ▸ small.1
    · have eq : b+2^n = a := by
        unfold b
        rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
        omega
      exact eq ▸ small.2

theorem pair_only (e : Evidence P k S) (low : a < 2^d)
    (within : k < 2^72 ∨ d ≤ 2^64) :
    let parent := degree2 (onDisk a d P)
    let children := degree2 (onDisk a (d+1) P) + degree2 (onDisk (a+2^d) (d+1) P)
    parent = children ∨ parent = children+2 := by
  have cap := e.ceiling low within
  have h := e.balance _ _ low
  have no := loss_zero_or_two_le P a d
  dsimp only at no ⊢
  by_cases early : d < 6
  · have := e.shallow _ _ low early;omega
  have pos := e.right low (by omega)
  by_cases eq : S a d=3
  · have := e.both low within eq;omega
  · omega

end Evidence
end Stripes.Parity
