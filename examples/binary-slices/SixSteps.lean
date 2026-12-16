import Twice

/-! In the integer experiment, at every positive multiple of six
even the complete set of prime-valued readings is independent of design. -/
namespace BinarySlices
open Finset

theorem lost_pair {n a : ℕ} (np : ¬Nat.Prime a) (np' : ¬Nat.Prime (ceiling n-a)) :
    primeView (omitPair n a) = primeView (grid (ceiling n)) := by
  ext p
  change (Nat.Prime p ∧ (p:ℝ) ∈ _ \ _) ↔ _
  rw [mem_sdiff]
  refine ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,?_⟩⟩
  intro mem
  rcases mem_insert.mp mem with left|right
  · exact np ((show p = a by exact_mod_cast left) ▸ h.1)
  rw [mem_singleton] at right
  exact np' ((show p = ceiling n-a by exact_mod_cast right) ▸ h.1)

theorem composite {a p : ℕ} (larger : p < a) (gt : 1 < p) (hit : p ∣ a) :
    ¬Nat.Prime a := fun h => larger.ne (((h.dvd_iff_eq gt.ne').mp hit).symm)

theorem periodic (k : ℕ) : 2^(6*k+4) % 21 = 16 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 6*(k+1)+4 = (6*k+4)+6 by omega,pow_add,Nat.mul_mod,ih]
    decide

theorem all_six {V : Type} {w : V → ℝ} {S : Finset V} (k : ℕ)
    (size : S.card = 6*k+6) (int : integerWeights w) (sep : apart w S 1)
    (sum : mass w S = (2:ℝ)^(6*k+6)+1) :
    primeView (spectrum w S) = primeView (grid (2^(6*k+6)+1)) := by
  let n := 6*k+4
  have lo : 2 ≤ n := by unfold n;omega
  have many : 16 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide : 0 < 2)
    (by unfold n;omega : 4 ≤ n)
  have mod21 : 2^n % 21 = 16 := periodic k
  have total : ceiling n = 4*2^n+1 := by rw [ceiling,pow_add];ring
  change primeView _ = primeView (grid (ceiling n))
  rcases one_of_three (n:=n) size int sep sum with a|b|c
  · rw [a,←outside]
    exact outer_primes (by omega)
  · rw [b]
    refine lost_pair (not_power lo) (composite (p:=7) (by omega) (by decide) ?_)
    omega
  rw [c]
  refine lost_pair (not_power (by omega)) (composite (p:=3) ?_ (by decide) ?_)
  · rw [pow_succ];omega
  rw [pow_succ];omega

theorem different_holes {n a b : ℕ} (lt : a < b) (hi : b ≤ 2^(n+1)) :
    omitPair n a ≠ omitPair n b := by
  have top : ceiling n = 2^(n+1)*2+1 := by rw [ceiling,pow_succ _ (n+1)]
  have right : (a:ℝ) ∈ omitPair n b := by
    have e : (a:ℝ) ≠ b := by exact_mod_cast lt.ne
    have f : (a:ℝ) ≠ ((ceiling n - b : ℕ) : ℝ) := by
      exact_mod_cast (by omega : a ≠ ceiling n-b)
    exact mem_sdiff.mpr ⟨on_grid (by omega),by simp [e,f]⟩
  intro h
  rw [←h] at right
  exact (mem_sdiff.mp right).2 (mem_insert_self ..)

theorem three_distinct (n : ℕ) (pos : 1 ≤ n) :
    omitPair n 1 ≠ omitPair n (2^n) ∧
    omitPair n 1 ≠ omitPair n (2^(n+1)) ∧
    omitPair n (2^n) ≠ omitPair n (2^(n+1)) := by
  have lt : 1 < (2:ℕ)^n := by
    have : 2 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide : 0 < 2) pos
    omega
  have gt : (2:ℕ)^n < 2^(n+1) := by rw [pow_succ];omega
  exact ⟨different_holes lt gt.le,different_holes (lt.trans gt) le_rfl,
    different_holes gt le_rfl⟩

#print axioms all_six
#print axioms three_distinct
end BinarySlices
