/-
The completed-zeta reflection is the Chris Pang–Hearthline PAL-RH argument,
Grativy6/rh_proof_redteam, 99c40f154e81e6ef4f6c348f2ab3b5302559bd5a,
pal-rh/PALRH.lean 56–88. It was also used in the local Mellin route.
Apache-2.0; see LICENSES/.
-/
module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic

/-! # The direction supplied by the mirror -/

@[expose] public section

open Complex

namespace CleanPeaches

/-- Recover the critical line from the right half-plane using the completed
zeta functional equation and the exact poles of the real gamma factor. -/
theorem rh_of_right (h : ∀ s : ℂ, 1/2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) :
    RiemannHypothesis := by
  intro s hs htriv hs1
  rcases lt_trichotomy s.re (1/2) with hlt | he | hgt
  · exfalso
    have hzero : s ≠ 0 := by
      rintro rfl
      rw [riemannZeta_zero] at hs
      norm_num at hs
    have hg : s.Gammaℝ ≠ 0 := by
      intro hγ
      obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp hγ
      cases n with
      | zero => exact hzero (by simpa using hn)
      | succ n =>
        apply htriv ⟨n, ?_⟩
        push_cast at hn ⊢
        linear_combination hn
    have hz : completedRiemannZeta s = 0 := by
      rw [riemannZeta_def_of_ne_zero hzero, div_eq_zero_iff] at hs
      exact hs.resolve_right hg
    have ht : 1/2 < (1-s).re := by rw [sub_re, one_re]; linarith
    have ht0 : (1-s : ℂ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
    have ht1 : (1-s : ℂ) ≠ 1 := by
      intro h'
      apply hzero
      linear_combination -h'
    apply h _ ht ht1
    rw [riemannZeta_def_of_ne_zero ht0, completedRiemannZeta_one_sub, hz, zero_div]
  · exact he
  · exact False.elim (h s hgt hs1 hs)

/-- A candidate zero right of the line and away from the pole would contradict Mathlib's
RH statement. Conversely the completed functional equation carries any left-side candidate
to that right side. -/
theorem rh_iff_right :
    RiemannHypothesis ↔ ∀ s : ℂ, 1/2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  refine ⟨?_, rh_of_right⟩
  intro hr s hre hs1 hz
  have htriv : ¬∃ n : ℕ, s = -2 * (n + 1) := by
    rintro ⟨n, rfl⟩
    norm_num [Complex.mul_re] at hre
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  exact (ne_of_gt hre) (hr s hz htriv hs1)

end CleanPeaches
