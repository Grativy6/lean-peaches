import clients.HeightTen
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-! External client. The low-height conclusion is stronger than requiring
that any nontrivial zeros there have real part one half. -/
namespace HeightCheck
open CleanPeaches

theorem no_nontrivial_zero {s : ℂ} (z : riemannZeta s = 0)
    (h : ¬ ∃ n : ℕ, s = -2*((n:ℂ)+1)) : 10 < |s.im| := by
  apply HeightTen.above_ten s z h
  intro e
  subst s
  exact riemannZeta_one_ne_zero z

example (s : ℂ) (z : riemannZeta s = 0) (h : ¬ ∃ n : ℕ, s = -2*((n:ℂ)+1))
    (low : |s.im| ≤ 10) : False := (no_nontrivial_zero z h).not_ge low

theorem first_readings :
    (∀ k : Fin 8, HeightTen.row.value (k.val+1) = 1) ∧
    HeightTen.cumulative 9 = -17/70 ∧ HeightTen.cumulative 10 = 4/105 ∧
    HeightTen.cumulative 11 = 0 ∧ HeightTen.cumulative 12 = 0 ∧
    HeightTen.cumulative 13 = -1 ∧ HeightTen.cumulative 15 = 0 := by decide +kernel

#print axioms first_readings
#print axioms PowerDifference.bound
#print axioms PowerDifference.tends
#print axioms SignedAbel.residual_sum
#print axioms SignedAbel.by_parts
#print axioms SignedAbel.limit
#print axioms SignedAbel.tail
#print axioms SignedAbel.obstruction
#print axioms AbelCounter.single
#print axioms AbelCounter.upper
#print axioms HeightTen.fits_primitive
#print axioms HeightTen.cap
#print axioms HeightTen.counted
#print axioms HeightTen.cost
#print axioms HeightTen.region
#print axioms HeightTen.right_half
#print axioms HeightTen.above_ten
#print axioms no_nontrivial_zero
end HeightCheck
