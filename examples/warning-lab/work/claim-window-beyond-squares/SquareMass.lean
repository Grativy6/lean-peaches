import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic
noncomputable section
namespace Window.Beyond.Filtering
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

variable {z n d : ℕ}

def muQ (n : ℕ) : ℚ := (μ n : ℤ)

def mass (z : ℕ) := ∑ d∈Icc 1 z, muQ d ^ 2 / d

theorem one_mobius (n : ℕ) : |muQ n|≤1 := by
  unfold muQ;exact_mod_cast abs_moebius_le_one (n:=n)

theorem inv_square (n : ℕ) :
    (∑ i∈Icc 1 (n+1), (1:ℚ)/(i:ℚ)^2) ≤ 2-1/((n:ℚ)+1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega)]
    apply le_trans (add_le_add_left ih _)
    push_cast
    have h : (0:ℚ)<n+1 := by positivity
    field_simp
    linarith

theorem twice (z : ℕ) : (∑ i∈Icc 1 z, (1:ℚ)/(i:ℚ)^2) ≤ 2 := by
  cases z with
  | zero => simp
  | succ z => exact (inv_square z).trans (sub_le_self _ (by positivity))

theorem compare_mass (z : ℕ) :
    (∑ i∈Icc 1 z,(1:ℚ)/i) ≤ 2*mass z := by
  have decomposition (i : ℕ) :
      ∃ p : ℕ × ℕ, 0 < i → 0<p.1 ∧ 0<p.2 ∧ p.1^2*p.2=i ∧ Squarefree p.2 := by
    by_cases pos : 0 < i
    · obtain ⟨a,b,pa,pb,eq,sf⟩ := Nat.sq_mul_squarefree_of_pos pos
      exact ⟨(b,a),fun _ => ⟨pb,pa,eq,sf⟩⟩
    exact ⟨(0,0),fun h => (pos h).elim⟩
  choose pair P using decomposition
  calc
    _ ≤ ∑ p∈(Icc 1 z) ×ˢ (Icc 1 z),
        ((1:ℚ)/(p.1:ℚ)^2)*(muQ p.2 ^ 2 / p.2) := by
      apply sum_le_sum_of_injOn pair
      · intro i hi j hj e
        have u := (P i (mem_Icc.mp hi).1).2.2.1
        rw [e] at u
        exact u.symm.trans (P j (mem_Icc.mp hj).1).2.2.1
      · intro q hq
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
        obtain ⟨pi,sz⟩ := mem_Icc.mp hi
        obtain ⟨pa,pb,eq,_⟩ := P i pi
        have a : (pair i).1≤(pair i).1^2 := by nlinarith
        have b := Nat.le_mul_of_pos_left (pair i).2 (pow_pos pa 2)
        have c := Nat.le_mul_of_pos_right ((pair i).1^2) pb
        exact mem_product.mpr ⟨mem_Icc.mpr ⟨pa,by omega⟩,mem_Icc.mpr ⟨pb,by omega⟩⟩
      · intro i hi
        obtain ⟨pa,pb,eq,sf⟩ := P i (mem_Icc.mp hi).1
        have sq : muQ (pair i).2 ^ 2 = 1 := by
          unfold muQ;exact_mod_cast moebius_sq_eq_one_of_squarefree sf
        have re : (i:ℚ)=(pair i).1^2*((pair i).2:ℚ) := by exact_mod_cast eq.symm
        rw [sq,re,div_mul_div_comm,one_mul]
      intro q _ _
      positivity
    _ = (∑ i∈Icc 1 z,(1:ℚ)/(i:ℚ)^2)*mass z := by
      rw [sum_product,mass,sum_mul]
      exact sum_congr rfl fun _ _ => by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_right (twice z) (by unfold mass;positivity)

end Window.Beyond.Filtering
