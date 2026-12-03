/-
The one-sided remainder estimate and the criterion are the credited community
arguments at m279. For ordinary zeta this receiver uses one modulus and its
principal character. The reflection is from Chris Pang and Hearthline's PAL-RH.
-/
module

public import CleanPeaches.CriticalLine
public import New.Reduction.OneSidedBound
import New.Reduction.Zeros.Criterion
import Mathlib.NumberTheory.LSeries.DirichletContinuation

@[expose] public section

open Filter DirichletCharacter

namespace CleanPeaches

/-- The precise part of the prime estimate consumed by the ordinary zeta receiver. -/
def PrimeClassBound : Prop :=
  ∀ β : ℝ, 1 / 2 < β → ∀ d : Nat.Primes, (d : ℕ) ≡ 9239 [MOD 18480] →
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, New.primeRemainder d 18480 x ≤ C * x ^ (β - 1)

/-- Specialize the proved one-sided estimate to one fixed residue class and exponent. -/
theorem primeClassBound : PrimeClassBound := by
  intro β hβ d hd
  refine ⟨128 * (18480 : ℕ).totient + 32, ?_⟩
  have exponent : β - 1 = -1 / 2 + (β - 1 / 2) := by ring
  rw [exponent]
  exact New.eventually_primeRemainder_le_mul_rpow (q₀ := 18480) (dvd_refl _) hd (sub_pos.2 hβ)

/-- An ordinary zeta zero would zero the principal L-function modulo 18480.
A separating exponent and the one-sided criterion rule that out in the right half-plane. -/
theorem zeta_right_of_primeClassBound (h : PrimeClassBound) :
    ∀ ρ : ℂ, 1 / 2 < ρ.re → ρ ≠ 1 → riemannZeta ρ ≠ 0 := by
  intro ρ hρ h₁
  obtain ⟨β, hβ, hβρ⟩ := exists_between hρ
  have hL := New.LFunction_ne_zero_of_primeRemainder_le
    (q₀ := 18480) (d₀ := 9239) (by decide) (by decide) (by decide)
    hβ (h β hβ) (1 : DirichletCharacter ℂ 18480) h₁ hβρ
  change LFunctionTrivChar 18480 ρ ≠ 0 at hL
  rw [LFunctionTrivChar_eq_mul_riemannZeta (N := 18480) h₁] at hL
  exact right_ne_zero_of_mul hL

/-- Mathlib's RH, from the fixed prime-class input and the PAL-RH reflection. -/
theorem riemannHypothesis : _root_.RiemannHypothesis :=
  rh_of_right (zeta_right_of_primeClassBound primeClassBound)

end CleanPeaches
