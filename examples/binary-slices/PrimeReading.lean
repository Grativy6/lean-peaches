import TwoHoles
import Mathlib.Data.Nat.Prime.Basic

/-! Keep only the prime-valued readings, in the same fixed grid unit. -/
namespace BinarySlices
open Finset

def primeView (X : Finset ℝ) : Set ℕ := {p | Nat.Prime p ∧ (p:ℝ) ∈ X}

theorem not_power {k : ℕ} (lo : 2 ≤ k) : ¬Nat.Prime (2^k) :=
  Nat.Prime.not_prime_pow' (by omega)

theorem outer_primes {k : ℕ} (lo : 2 ≤ k) :
    primeView (spectrum edge (range k)) = primeView (grid (2^k+1)) := by
  ext p
  rw [outer_gaps k lo]
  change (_ ∧ _ ∈ _ \ _) ↔ _ ∧ _ ∈ _
  rw [mem_sdiff]
  refine ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,?_⟩⟩
  intro mem
  rw [mem_insert,mem_singleton] at mem
  rcases mem with a|b
  · exact h.1.ne_one (by exact_mod_cast a)
  exact not_power lo ((show p=2^k by exact_mod_cast b) ▸ h.1)

theorem prime_switch (n : ℕ) (lo : 2 ≤ n) :
    primeView (spectrum edge (range (n+1))) =
      primeView (spectrum (bumped n 2) (range (n+1))) ↔
      ¬Nat.Prime (2^n+1) := by
  rw [outer_primes (by omega),inner_gaps]
  constructor
  · intro same pr
    have yes : 2^n+1 ∈ primeView (grid (2^(n+1)+1)) := by
      exact ⟨pr,on_grid (by rw [pow_succ];omega)⟩
    rw [same] at yes
    have no := (mem_sdiff.mp yes.2).2
    exact no (by simp)
  intro fail
  ext p
  change (_ ∧ _ ∈ _) ↔ _ ∧ _ ∈ _ \ _
  rw [mem_sdiff]
  refine ⟨fun h => ⟨h.1,h.2,?_⟩,fun h => ⟨h.1,h.2.1⟩⟩
  intro mem
  rw [mem_insert,mem_singleton] at mem
  rcases mem with a|b
  · exact not_power lo ((show p=2^n by exact_mod_cast a) ▸ h.1)
  exact fail ((show p=2^n+1 by exact_mod_cast b) ▸ h.1)

theorem seventeen :
    17 ∈ primeView (spectrum edge (range 5)) ∧
    17 ∉ primeView (spectrum (bumped 4 2) (range 5)) := by
  rw [outer_primes (by decide),show 5 = 4+1 by rfl,inner_gaps]
  refine ⟨⟨by decide +kernel,on_grid (by decide)⟩,?_⟩
  intro h
  exact (mem_sdiff.mp h.2).2 (by norm_num)

#print axioms prime_switch
#print axioms seventeen
end BinarySlices
