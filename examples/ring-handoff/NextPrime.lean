import Arithmetic
import First
import Mathlib.Data.Nat.Prime.Infinite

/- Interpret the outcome after the operational proofs. -/
namespace NextPrime
open First Arithmetic

theorem translate (n h : ℕ) :
    worksAt n h ↔ n+1<h ∧ Nat.Prime h := by
  cases h with
  | zero => simp [worksAt]
  | succ h => exact criterion n _

theorem next (n h : ℕ) :
    first n h ↔ n+1<h ∧ Nat.Prime h ∧ ∀ d, n+1<d → Nat.Prime d → h≤d := by
  constructor
  · rintro ⟨p,q⟩
    obtain ⟨l,g⟩ := (translate n h).mp p
    exact ⟨l,g,fun d m u => q d ((translate n d).mpr ⟨m,u⟩)⟩
  rintro ⟨l,p,q⟩
  refine ⟨(translate n h).mpr ⟨l,p⟩,?_⟩
  intro d g
  obtain ⟨m,u⟩ := (translate n d).mp g
  exact q d m u

theorem exists_unique (n : ℕ) : ∃! h, first n h := by
  have e : ∃ h, worksAt n h := by
    obtain ⟨h,g,p⟩ := Nat.exists_infinite_primes (n+2)
    exact ⟨h,(translate n h).mpr ⟨g,p⟩⟩
  classical
  refine ⟨Nat.find e,⟨Nat.find_spec e,fun _ g => Nat.find_min' e g⟩,?_⟩
  intro y h
  exact Nat.le_antisymm (h.2 _ (Nat.find_spec e)) (Nat.find_min' e h.1)

theorem prime_check : Nat.Prime 19 ∧ ∀ d, 17<d → Nat.Prime d → 19≤d :=
  ((next _ _).mp nineteen).2

end NextPrime
