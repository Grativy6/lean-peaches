import DivisorRate
import MainTerm
noncomputable section
namespace Window.BlockPrice.Sieve
open Window.PowerGap Window.Beyond Finset ArithmeticFunction
open Window.Beyond.Filtering (muQ collapse common)

variable {z a b d n : ℕ}

def weight (z a : ℕ) : ℚ :=
  ∑ j∈Icc 1 z, if a∣j then muQ j/j.totient*muQ (j/a) else 0

def probe (z n : ℕ) : ℚ :=
  ∑ a∈Icc 1 z, if a∣n then a*weight z a else 0

theorem first_weight (z : ℕ) : weight z 1=amount z := by
  apply sum_congr rfl
  intro j _
  rw [ite_eq_left (one_dvd j),Nat.div_one]
  ring

theorem on_prime (pr : n.Prime) (big : z<n) (pos : 0<z) : probe z n=amount z := by
  rw [probe,sum_eq_single_of_mem 1 (mem_Icc.mpr ⟨le_rfl,pos⟩)]
  · simp [first_weight]
  intro i hi ne
  have no : ¬ i∣n := fun h => ((mem_Icc.mp hi).2.trans_lt big).ne
    ((pr.eq_one_or_self_of_dvd i h).resolve_left ne)
  rw [ite_eq_right no]

theorem compressed (hd : d∈Icc 1 z) :
    (∑ a∈Icc 1 z with d∣a,weight z a)=muQ d/d.totient := by
  unfold weight
  rw [sum_comm,sum_eq_single_of_mem d hd]
  · rw [←sum_filter,filter_filter,←mul_sum,collapse hd hd,ite_eq_left rfl,mul_one]
  intro j hj ne
  rw [←sum_filter,filter_filter,←mul_sum,collapse hd hj,ite_eq_right (Ne.symm ne),mul_zero]


def term (z a b : ℕ) : ℚ := (a.gcd b:ℚ)*weight z a*weight z b

theorem expand_term (ha : a∈Icc 1 z) (hb : b∈Icc 1 z) :
    term z a b = ∑ d∈Icc 1 z, (d.totient:ℚ)*
      (if d∣a then weight z a else 0)*(if d∣b then weight z b else 0) := by
  rw [term,common ha hb,sum_mul,sum_mul]
  apply sum_congr rfl
  intro d _
  by_cases x : d∣a <;> by_cases y : d∣b <;> simp [x,y]

theorem diagonal (z : ℕ) :
    ∑ a∈Icc 1 z, ∑ b∈Icc 1 z,term z a b =
      ∑ d∈Icc 1 z, (d.totient:ℚ)*(muQ d/d.totient)^2 := by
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


theorem calibrated (z : ℕ) :
    (∑ a∈Icc 1 z, ∑ b∈Icc 1 z,term z a b) = amount z := by
  rw [diagonal,amount]
  apply sum_congr rfl
  intro d hd
  have t := Nat.totient_pos.mpr (mem_Icc.mp hd).1
  field_simp

end Window.BlockPrice.Sieve
