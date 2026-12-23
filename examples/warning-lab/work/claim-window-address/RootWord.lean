import Readings
namespace Window.Address
open Window.K Window.Warning Window.Samples Window.Scale Window.Turn Window.EvenRoot

-- Discard the known suffix. Its last digit can change under rounding,
-- but the quotient after t+1 places is the same for either sign.
def fromRoot (m t L b : ℕ) := (word m b 0 / 2^(t+1)) % 2^L

theorem digits {m t b n : ℕ} (p : 0<m) (u : Uniform m t)
    (hit : ways n (2*m)=2^b)
    (paid : Window.EvenRoot.size m 0 ≤ shift (2*m) n) (L : ℕ) :
    fromRoot m t L b=seen m t L n := by
  have f := floor_rule p hit paid
  rw [pow_zero,one_mul,←Window.Scale.row,crop u] at f
  have g : (0:ℤ)<2^t := by positivity
  have z : 0 < (2:ℤ)^(t+1) := by positivity
  have bnd : (↑(signBit m).toNat:ℤ)≤1 := by exact_mod_cast Bool.toNat_le _
  have e : (word m b 0:ℤ)/(2:ℤ)^(t+1) = Window.Address.value m t n := by
    rw [Int.ediv_eq_iff_of_pos z,mul_comm (Window.Address.value _ _ _),pow_succ]
    rw [pow_succ] at f
    omega
  unfold fromRoot seen takeBits
  apply Nat.cast_injective (R:=ℤ)
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity)),←e]
  push_cast
  rfl

def Late (n k b : ℕ) := k<n ∧ n≠2*k+1 ∧ ways n k=2^b

theorem real_hit {n k b : ℕ} (w : Late n k b) : Extra n k :=
  (power_iff _ _).mpr ⟨w.1,b,w.2.2⟩

theorem depth_min {n k b : ℕ} (w : Late n k b) : 2*k≤b := by
  have a := halfway_divides _ _ (real_hit w)
  rw [w.2.2] at a
  exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)).mp a

end Window.Address
