import MirrorLaw
import StripeOrigin

namespace Stripes.Mirror
open Window.Settling

/-- The original two endings and both exceptional words are interchanged. -/
theorem reflects10 {k l : ℕ} (mirror : (k+l)%128=9) :
    loss (cleared k) 10 7=loss (cleared l) 10 7 := by
  rw [first_loss,first_loss]
  have k0 := Nat.mod_mod_of_dvd k (by decide : 32 ∣ 128)
  have l0 := Nat.mod_mod_of_dvd l (by decide : 32 ∣ 128)
  split_ifs <;> omega

set_option maxRecDepth 15000
set_option maxHeartbeats 3000000

theorem first138 : checkTrace 187 10 138 8 15 (23,23,24) (2,0,0) := by decide +kernel
theorem second138 : checkTrace 974 10 138 8 16 (24,24,26) (2,0,2) := by decide +kernel

theorem lose138 {k : ℕ} (h : k%1024=187) : loss (cleared k) 138 8=2 := by
  rw [cleared_loss,(trace_law (by decide) first138 h).2]
  rfl

theorem keep138 {k : ℕ} (h : k%1024=974) : loss (cleared k) 138 8=0 := by
  rw [cleared_loss,(trace_law (by decide) second138 h).2]
  rfl

/-- Arbitrarily many matching digits of reflection are insufficient
    for the next split, even though the first split is unchanged. -/
theorem fails138 {e : ℕ} (large : 10 ≤ e) :
    ∃ k l, k+l=137+2^e ∧ loss (cleared k) 10 7=loss (cleared l) 10 7 ∧
      loss (cleared k) 138 8=2 ∧ loss (cleared l) 138 8=0 := by
  have high := Nat.pow_le_pow_right (by decide : 0 < 2) large
  have dv : 1024 ∣ 2^e := Nat.pow_dvd_pow 2 large
  have rem := Nat.mod_eq_zero_of_dvd dv
  exact ⟨187,2^e-50,by omega,reflects10 (by omega),lose138 (by decide),keep138 (by omega)⟩

end Stripes.Mirror
