import FortySixCost
import SkipAhead

namespace Window.Missing
open Window.K Window.Warning Window.Turn Window.EvenRoot Window.Address Window.Scale

-- The arithmetic quotient drops exactly the suffix already known.
-- This is the rounding argument of One digit later, specialized
-- here so that no other allowance's search needs to be imported.
def readRoot (L b : ℕ) := (word 23 b 0 / 2^28)%2^L

theorem shifted {n b : ℕ} (hit : ways n 46=2^b)
    (paid : Window.EvenRoot.size 23 0≤shift 46 n) (L : ℕ) :
    readRoot L b=seen 23 (Scale.free 23) L n := by
  have f := floor_rule (m:=23) (by decide) hit paid
  have u := uniform_odd (by decide : 23%2=1)
  rw [pow_zero,one_mul,←Window.Scale.row,crop u] at f
  have sm : (↑(signBit 23).toNat:ℤ)≤1 := by exact_mod_cast Bool.toNat_le _
  rw [positions.2] at f ⊢
  have e : (word 23 b 0:ℤ)/(2:ℤ)^28 = Window.Address.value 23 27 n := by
    rw [Int.ediv_eq_iff_of_pos (by positivity),mul_comm (Window.Address.value _ _ _)]
    norm_num at f ⊢
    omega
  unfold readRoot seen takeBits
  apply Nat.cast_injective (R:=ℤ)
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity)),←e]
  push_cast
  rfl

set_option exponentiation.threshold 150000 in
theorem billed {n : ℕ} (h : Later n) :
    Window.EvenRoot.size 23 0≤shift 46 n := by
  have b : 2^1024≤n :=
    (Nat.pow_le_pow_right (by decide) (by decide : 1024≤131075)).trans (late_floor h)
  exact ready_at (cost46.trans (by exact_mod_cast b))

theorem exponent_read {x y b c : ℕ} (u : Later x) (v : Later y)
    (hx : ways x 46=2^b) (hy : ways y 46=2^c)
    (same : readRoot 9 b=readRoot 9 c) : x=y := by
  rw [shifted hx (billed u),shifted hy (billed v)] at same
  exact nine u v same

theorem possible {x b : ℕ} (u : Later x) (hx : ways x 46=2^b) :
    some (readRoot 9 b) ∈ catalogue 93 0 := by
  rw [shifted hx (billed u),catalogue_iff le_rfl]
  exact ⟨x,.inr ⟨Nat.zero_le _,other_power u⟩,deep_label (other_power u)⟩

end Window.Missing
