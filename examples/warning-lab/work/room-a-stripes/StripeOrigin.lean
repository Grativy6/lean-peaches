import FirstStripe
import StripeRoots

noncomputable section
namespace Stripes
open Window.Settling Polynomial

theorem sign_invariant (P : ℤ[X]) (k a d : ℕ) :
    degree2 (onDisk a d (C ((-1:ℤ)^k)*P)) = degree2 (onDisk a d P) := by
  by_cases h : P = 0
  · simp [h]
  rw [disk_mul,show onDisk a d (C ((-1:ℤ)^k)) = C ((-1:ℤ)^k) by simp [onDisk],
    product_degree _ _ (by simp) (disk_nonzero h _ _)]
  have bound := ordinary_bound (C ((-1:ℤ)^k))
  rw [natDegree_C] at bound
  rw [Nat.eq_zero_of_le_zero bound,zero_add]

theorem cleared_loss (k a d : ℕ) : loss (cleared k) a d = loss (segment k k) a d := by
  have ev (i : ℕ) (le : i ≤ k) :
      (cleared k).eval (i:ℤ) = (k.factorial:ℤ) * 2^i := by
    rw [cleared_at,Window.K.saturated _ _ le]
    push_cast
    rfl
  rw [interpolate k (cleared k) (cleared_degree k).2.le ev]
  simp only [loss,sign_invariant]

/-- Exact local rule. A zero here says nothing about other splits. -/
theorem first_loss (k : ℕ) :
    loss (cleared k) 10 7 =
      if (k % 32 = 14 ∨ k % 32 = 27) ∧ k % 128 ≠ 59 ∧ k % 128 ≠ 78 then 2 else 0 := by
  rw [cleared_loss,(first_trace k).2,patternAt]
  split_ifs <;> simp [dropOf] <;> omega

theorem first_iff (k : ℕ) :
    0 < loss (cleared k) 10 7 ↔
      k%128=14 ∨ k%128=27 ∨ k%128=46 ∨ k%128=91 ∨ k%128=110 ∨ k%128=123 := by
  rw [first_loss,← Nat.mod_mod_of_dvd k (by decide : 32 ∣ 128)]
  have b : k%128 < 128 := Nat.mod_lt _ (by decide)
  split <;> omega

end Stripes
