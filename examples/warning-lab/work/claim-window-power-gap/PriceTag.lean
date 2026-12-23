import StrongerMass
import WeightCost
noncomputable section
namespace Window.PowerGap
open Finset Window.Beyond.Filtering

structure PriceTag (z E R : ℕ) : Prop where
  sieve : 0<z
  cap : 0<E
  level : 1≤R
  enough : (R:ℚ) ≤ mass z
  fee_bound : (∑ a∈Icc 1 z,fee z a)^2 ≤ (E:ℚ)

theorem width_bound (s : ℕ) : 45*(s+8)+1≤(2^(s+8))^2 := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [show s+1+8=s+8+1 by omega,pow_succ 2 (s+8),mul_pow]
    omega

theorem booking (s : ℕ) : PriceTag ((2^(s+8))^45) ((2^(s+8))^94) (18*(s+8)) := by
  refine ⟨by positivity,by positivity,by omega,?_,?_⟩
  · rw [←pow_mul,mul_comm (s+8) 45]
    have e := more_mass (45*(s+8))
    push_cast at e ⊢
    linarith
  let C : ℕ := 2^(s+8)
  have bill : (∑ a∈Icc 1 (C^45),fee (C^45) a) ≤ (C:ℚ)^47 := by
    have u : C^45=2^(45*(s+8)) := by unfold C;rw [←pow_mul,mul_comm 45]
    rw [u]
    apply (cost _).trans
    rw [show (C:ℚ)^47=(C:ℚ)^45*(C:ℚ)^2 by ring]
    have low : (↑(45*(s+8):ℕ):ℚ)+1 ≤ (C:ℚ)^2 := by exact_mod_cast width_bound s
    have pay : (2:ℚ)^(45*(s+8))=(C:ℚ)^45 := by exact_mod_cast u.symm
    rw [pay]
    exact mul_le_mul_of_nonneg_left low (by positivity)
  change (∑ a∈Icc 1 (C^45),fee (C^45) a)^2≤(↑(C^94:ℕ):ℚ)
  rw [Nat.cast_pow,show (C:ℚ)^94=((C:ℚ)^47)^2 by ring]
  exact pow_le_pow_left₀ (sum_nonneg (fun _ _ => abs_nonneg _)) bill _

end Window.PowerGap
