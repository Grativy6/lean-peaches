import LargerRows
namespace Window.Scale
open Finset Window.EvenRoot Window.Turn

-- A symmetric convolution can be differentiated in either factor.
-- At order n+1 this puts the binomial coefficients of row n on one side.
def weighted (a : ℕ → ℤ) (n : ℕ) :=
  ∑ i ∈ range (n+1), (n.choose i:ℤ)*a i*a (n+1-i)

theorem halve (a : ℕ → ℤ) (n : ℕ) :
    (∑ i ∈ range (n+2), ((n+1).choose i:ℤ)*a i*a (n+1-i)) =
      2*weighted a n := by
  rw [sum_range_succ']
  have mirror : (∑ i ∈ range (n+1), (n.choose i:ℤ)*a (i+1)*a (n-i)) =
      weighted a n := by
    rw [weighted,←sum_range_reflect _ (n+1)]
    apply sum_congr rfl
    intro i hi
    have le := mem_range.mp hi
    rw [Nat.add_sub_cancel,Nat.choose_symm (by omega),Nat.sub_sub_self (by omega),
      show n-i+1=n+1-i by omega]
    ring
  simp only [Nat.choose_succ_succ,Nat.choose_zero_right,
    Nat.sub_zero,Nat.add_sub_add_right,Nat.cast_one,Nat.cast_add,add_mul,sum_add_distrib]
  rw [mirror,add_assoc,one_mul] -- align the other half
  rw [show 2*weighted a n=weighted a n+weighted a n by ring]
  congr 1
  have h := sum_range_succ' (fun i => (n.choose i:ℤ)*a i*a (n+1-i)) (n+1)
  rw [sum_range_succ] at h
  simp only [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), Nat.cast_zero,zero_mul,
    Nat.sub_zero,add_zero,Nat.choose_zero_right,Nat.cast_one,one_mul,
    Nat.add_sub_add_right] at h
  exact h.symm

def jet (m i : ℕ) : ℤ := (i.factorial:ℤ)*coeffRoot m i

theorem differentiate (m n : ℕ) (le : n+1≤m) :
    ((n+1).factorial:ℤ) * (D m^2*coeff (2*m) (n+1)) = 2*weighted (jet m) n := by
  rw [←fixed_product _ _ le,conv,mul_sum,←halve]
  apply sum_congr rfl
  intro i hi
  have t := mem_range.mp hi
  have bin := congrArg (Nat.cast : ℕ → ℤ)
    (Nat.choose_mul_factorial_mul_factorial (by omega : i≤n+1))
  push_cast at bin
  rw [←bin,jet,jet]
  ring

theorem jet_zero (m : ℕ) : jet m 0=D m := by simp [jet,top]

end Window.Scale
