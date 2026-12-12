import clients.HeightFiftyThree
import clients.ShortSamples
import clients.PrimeSavings

/-! Independent finite result and three necessary consequences of
a possible failure in the remaining range. All inequalities in the
last three fields concern natural numbers or rational numbers. -/
namespace CleanPeaches.Independent
open Filter

/-- A common requirement at all sufficiently large sizes. Each
fixed allowance has its own starting point. -/
structure Obstruction : Prop where
  samples : ∀ C : ℕ, ∀ᶠ a : ℕ in atTop, C * (2*a^2)^2 < QuotientReturn.cost a
  primes : ∀ d : ℕ, ∀ᶠ H : ℕ in atTop,
    H^d * PrimeSigns.count H < 2^(PrimeSigns.primes H).card
  flips : ∀ C : ℕ, ∀ᶠ H : ℕ in atTop, ∃ p ∈ PrimeSigns.primes H,
    (C:ℚ)*H^2 < PrimeSigns.gain H (PrimeSigns.primes H) p

theorem forced (no : ¬ _root_.RiemannHypothesis) : Obstruction := by
  refine ⟨fun C ↦ ?_,PrimeSigns.rare no,fun C ↦ eventually_atTop.mpr (PrimeSigns.prime_forced no C)⟩
  rw [eventually_atTop]
  by_contra! small
  exact no (QuotientReturn.rh_of_samples (C:=C) small)

/-- This implication leaves a mathematical premise. -/
theorem rh_of_escape (escape : ¬ Obstruction) : _root_.RiemannHypothesis := by
  by_contra no
  exact escape (forced no)

/-- All nontrivial zeros satisfy the ordinary conclusion or lie
above the verified range and force all three arithmetic tests to fail. -/
theorem certificate (s : ℂ) (zero : riemannZeta s = 0)
    (nt : ¬ ∃ n : ℕ, s = -2 * ((n:ℂ)+1)) :
    s.re = 1/2 ∨ (53 < |s.im| ∧ Obstruction) := by
  rcases eq_or_ne s.re (1/2) with line|off
  · exact Or.inl line
  have high : 53 < |s.im| :=
    lt_of_not_ge fun h ↦ off (HeightFiftyThree.through_53 s zero nt h)
  have np : s ≠ 1 := by rintro rfl; exact riemannZeta_one_ne_zero zero
  exact Or.inr ⟨high,forced fun rh ↦ off (rh s zero nt np)⟩

end CleanPeaches.Independent
