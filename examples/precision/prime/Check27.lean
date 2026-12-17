import Noise27
import Diagonal27

/-! Two observable failures, both checked separately from the positive route. -/
noncomputable section
namespace Twist27
open New Quiet24 Real Filter

theorem no_first_power {q : ℕ} [NeZero q] (P : Parameters) (hq : P.q₀ = q) :
    lambdaKResidueClass P.d q (P.d^1) ≠ log P.d := by
  have h := log_pos (Nat.one_lt_cast.mpr P.d_prime.one_lt)
  rw [pow_one,lambdaKResidueClass_eq_ite,ite_eq_right (square P hq).2]
  exact h.ne

theorem seventeen {β : ℝ} (above : 1/2 < β) (H : ℝ) {ε : ℝ} (eps : 0 < ε) (X : ℕ) :
    ∃ (P : Parameters) (S : Finset ℕ), P.q₀ = 18480 ∧ X < P.d ∧ Clear 18480 β H P ∧
      0 < jump P ∧ jump P < ε ∧ S.card = 17 ∧
      (∀ p ∈ S, P.d^2+1 ≤ p ∧ p.Prime ∧ p ≡ 1 [MOD 18480]) ∧
      (answers 18480 β H (P.d^2) S (gap P 18480 1 (P.d^2))).ncard = 131072 ∧
      (answers 18480 β H (P.d^2+1) S (gap P 18480 1 (P.d^2+1))).ncard = 1 ∧
      (answers 18480 β H (P.d^2+1) S (gap P 18480 1 (P.d^2+1)+jump P)).ncard = 131072 := by
  simpa only [show (2:ℕ)^17 = 131072 by decide] using
    fragile (q:=18480) (dvd_refl _) above H eps 17 X

end Twist27
end
