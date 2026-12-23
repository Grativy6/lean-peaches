import DivisorWeights
noncomputable section
namespace Window.Beyond.Filtering
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

variable {z a b d : ℕ}

def term (z a b : ℕ) : ℚ := (a.gcd b:ℚ)*weight z a*weight z b

theorem common (ha : a∈Icc 1 z) (hb : b∈Icc 1 z) :
    (a.gcd b:ℚ) =
    ∑ d∈Icc 1 z, if d∣a ∧ d∣b then (d.totient:ℚ) else 0 := by
  have pos := Nat.gcd_pos_of_pos_left b (mem_Icc.mp ha).1
  have lim := (Nat.gcd_le_right a (mem_Icc.mp hb).1).trans (mem_Icc.mp hb).2
  have eq : (Icc 1 z).filter (fun d => d∣a ∧ d∣b)=(a.gcd b).divisors := by
    ext d
    rw [mem_filter,mem_Icc,←Nat.dvd_gcd_iff,Nat.mem_divisors]
    refine ⟨fun t => ⟨t.2,pos.ne'⟩,fun t => ?_⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos t.1 pos,(Nat.le_of_dvd pos t.1).trans lim⟩,t.1⟩
  rw [←sum_filter,eq,←Nat.cast_sum,Nat.sum_totient]

theorem expand_term (ha : a∈Icc 1 z) (hb : b∈Icc 1 z) :
    term z a b = ∑ d∈Icc 1 z, (d.totient:ℚ)*
      (if d∣a then weight z a else 0)*(if d∣b then weight z b else 0) := by
  rw [term,common ha hb,sum_mul,sum_mul]
  apply sum_congr rfl
  intro d _
  by_cases x : d∣a <;> by_cases y : d∣b <;> simp [x,y]

theorem diagonal (z : ℕ) :
    ∑ a∈Icc 1 z, ∑ b∈Icc 1 z,term z a b =
      ∑ d∈Icc 1 z, (d.totient:ℚ)*(muQ d/d)^2 := by
  calc
    _ = ∑ a∈Icc 1 z, ∑ b∈Icc 1 z, ∑ d∈Icc 1 z, (d.totient:ℚ)*
        (if d∣a then weight z a else 0)*(if d∣b then weight z b else 0) :=
      sum_congr rfl fun _ ha => sum_congr rfl fun _ hb => expand_term ha hb
    _ = _ := by
      conv_lhs =>
        enter [2,a]
        rw [sum_comm]
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      rw [←compressed hd,sum_filter,pow_two,←mul_assoc]
      simp only [mul_sum,sum_mul]
      rw [sum_comm]

theorem main_bound (z : ℕ) :
    (∑ a∈Icc 1 z, ∑ b∈Icc 1 z,term z a b) ≤ mass z := by
  rw [diagonal,mass]
  apply sum_le_sum
  intro d hd
  have pos : (0:ℚ)<d := by exact_mod_cast (mem_Icc.mp hd).1
  calc
    _ ≤ (d:ℚ)*(muQ d/d)^2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.totient_le d) (sq_nonneg _)
    _ = _ := by field_simp

end Window.Beyond.Filtering
