import TotientPanel
noncomputable section
namespace Window.BlockPrice.Sieve
open Window.PowerGap Window.Beyond Finset ArithmeticFunction
open Window.Beyond.Filtering (muQ collapse common)

open Window.Beyond.Filtering (one_mobius)

variable {z a i : ℕ}

def fee (z a : ℕ) := |(a:ℚ)*weight z a|

theorem charge_one (hi : i ∈ Icc 1 z) :
    (∑ a∈Icc 1 z, |(a:ℚ)*(if a∣i then muQ i/i.totient*muQ (i/a) else 0)|) ≤
       2*(i.divisors.card:ℚ) := by
  obtain ⟨pi,le⟩ := mem_Icc.mp hi
  by_cases sf : Squarefree i
  · have h := Nat.totient_pos.mpr pi
    have rel : (Icc 1 z).filter (fun a => a∣i)=i.divisors := by
      ext a;rw [mem_filter,mem_Icc,Nat.mem_divisors]
      exact ⟨fun t => ⟨t.2,by omega⟩,fun t =>
        ⟨⟨Nat.pos_of_dvd_of_pos t.1 pi,(Nat.le_of_dvd pi t.1).trans le⟩,t.1⟩⟩
    have cost := (factor_sum i sf).trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (by unfold factor;split <;> decide : factor i≤2)))
    calc
      _ ≤ ∑ a∈Icc 1 z, (if a∣i then (a:ℚ)/i.totient else 0) := by
        apply sum_le_sum
        intro a _
        split
        · rw [abs_mul,abs_mul,abs_div,abs_of_nonneg (Nat.cast_nonneg a : (0:ℚ)≤a),
            abs_of_nonneg (Nat.cast_nonneg _ : (0:ℚ)≤ i.totient)]
          calc
            _ ≤ (a:ℚ)*(1/i.totient*1) := by gcongr <;> exact one_mobius _
            _ = _ := by rw [mul_one,mul_one_div]
        simp
      _ ≤ _ := by
        rw [←sum_filter,rel,←sum_div,div_le_iff₀ (by exact_mod_cast h :
          (0:ℚ) < i.totient)]
        rw [←Nat.cast_sum]
        exact_mod_cast cost
  have zero : muQ i=0 := by unfold muQ;exact_mod_cast moebius_eq_zero_of_not_squarefree sf
  simp only [zero,zero_div,zero_mul,ite_self,mul_zero,abs_zero,sum_const_zero]
  positivity

theorem cost (z u : ℕ) (size : z<2^u) :
    ∑ a∈Icc 1 z, fee z a ≤ (↑(2*u*z:ℕ):ℚ) := by
  calc
    _ ≤ ∑ a∈Icc 1 z, ∑ i∈Icc 1 z, |(a:ℚ)*(if a∣i then muQ i/i.totient*muQ (i/a) else 0)| := by
      apply sum_le_sum
      intro a _
      rw [fee,weight,mul_sum];exact abs_sum_le_sum_abs ..
    _ ≤ _ := by
      rw [sum_comm]
      apply le_trans (sum_le_sum fun j hj => charge_one hj)
      rw [←mul_sum]
      have u := Nat.mul_le_mul_left 2 (total_number z u size)
      rw [←mul_assoc] at u
      exact_mod_cast u

structure Ticket (z E R : ℕ) : Prop where
  sieve : 0<z
  cap : 0<E
  level : 1≤R
  enough : (R:ℚ) ≤ amount z
  fee_bound : (∑ a∈Icc 1 z,fee z a)^2 ≤ (E:ℚ)

theorem room (s : ℕ) : 2*(9*(s+8)+1)≤2^(s+8) := by
  induction s with
  | zero => decide
  | succ s ih => rw [show s+1+8=s+8+1 by omega,pow_succ];omega

theorem full (s : ℕ) :
    Ticket ((2^(s+8))^9) ((2*(9*(s+8)+1)*(2^(s+8))^9)^2) (6*(s+8)) := by
  refine ⟨by positivity,by positivity,by omega,?_,?_⟩
  · rw [←pow_mul,mul_comm (s+8) 9]
    have h := lower (9*(s+8))
    push_cast at h ⊢
    linarith
  have le : ((2:ℕ)^(s+8))^9<2^(9*(s+8)+1) := by
    rw [←pow_mul,mul_comm 9];exact Nat.pow_lt_pow_right (by decide) (by omega)
  rw [Nat.cast_pow]
  exact pow_le_pow_left₀ (sum_nonneg (fun _ _ => abs_nonneg _)) (cost _ _ le) _

end Window.BlockPrice.Sieve
