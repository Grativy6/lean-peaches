import CoefficientBound
namespace Window.Turn
open Finset

def residual (k : ℕ) (x : ℤ) := poly k x-x^k
def error (k : ℕ) (x : ℤ) := residual k x - coeff k (start k) * x^(k-start k)
def upper (k : ℕ) : ℤ := ((k:ℤ)+1) * scale k^(start k+1)
def threshold (k : ℕ) := 4*upper k

theorem collect {k : ℕ} (lo : 2≤k) (x : ℤ) :
    error k x = ∑ i ∈ Ico (start k+1) (k+1), coeff k i*x^(k-i) := by
  have e := sum_range_add_sum_Ico (fun i => coeff k i*x^(k-i))
    (Nat.succ_le_succ (first_nonzero lo).1)
  have p : 0<start k := by unfold start;split <;> decide
  rw [sum_range_succ,sum_eq_single_of_mem 0 (mem_range.mpr p) (by
    intro i mi ne
    rw [(first_nonzero lo).2.2.1 i (Nat.pos_of_ne_zero ne) (mem_range.mp mi),zero_mul]),
    head,one_mul,Nat.sub_zero] at e
  rw [error,residual,poly,form,←e]
  ring

theorem each {k i : ℕ} {x : ℤ} (pos : 0<k) (hi : scale k≤x)
    (later : start k+1 ≤ i) (le : i≤k) :
    |x*(coeff k i*x^(k-i))| ≤ scale k^(start k+1)*x^(k-start k) := by
  have sp := scale_strict pos
  have xp : 0≤x := by omega
  rw [abs_mul,abs_mul,abs_pow,abs_of_nonneg xp]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (coefficient k i) (pow_nonneg xp _)) xp)
  have a : scale k^i ≤ scale k^(start k+1) * x^(i-(start k+1)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by omega : 0≤scale k) hi (i-(start k+1))) (by positivity))
    rw [←pow_add,Nat.add_sub_of_le later]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right a (pow_nonneg xp _)) xp)
  rw [mul_assoc (scale k^_),mul_left_comm x,←pow_add,←pow_succ',
    show i-(start k+1)+(k-i)+1=k-start k by omega]

theorem tail {k : ℕ} {x : ℤ} (lo : 2≤k) (hi : scale k≤x) :
    x*|error k x| ≤ upper k*x^(k-start k) := by
  have s := scale_strict (by omega : 0<k)
  have p : 0≤x := by omega
  have c : ((Ico (start k+1) (k+1)).card:ℤ) ≤ (k:ℤ)+1 := by
    rw [Nat.card_Ico]
    omega
  rw [← abs_of_nonneg p,←abs_mul,abs_of_nonneg p,collect lo,mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (sum_le_sum (g:=fun _ => scale k^(start k+1)*x^(k-start k)) (by
    intro i h
    obtain ⟨l,u⟩ := mem_Ico.mp h
    exact each (by omega) hi l (by omega)))
  rw [sum_const,nsmul_eq_mul,upper,mul_assoc]
  exact mul_le_mul_of_nonneg_right c (by positivity)

theorem scale_le {k : ℕ} (pos : 0<k) : scale k ≤ upper k := by
  have p := scale_strict pos
  have h : scale k ^ 1 ≤ scale k^(start k+1) := pow_le_pow_right₀ p (by omega)
  rw [pow_one] at h
  exact h.trans (le_mul_of_one_le_left (by omega) (by omega))

theorem head_le {k : ℕ} (pos : 0<k) : |coeff k (start k)| ≤ upper k := by
  have p := scale_strict pos
  have h := (coefficient k (start k)).trans
    (pow_le_pow_right₀ p (Nat.le_succ (start k)))
  exact h.trans (le_mul_of_one_le_left (by positivity) (by omega))

theorem small {k : ℕ} {x : ℤ} (lo : 2≤k) (hi : threshold k≤x) :
    4*|error k x| ≤ x^(k-start k) := by
  have sp := scale_strict (by omega : 0<k)
  have t := scale_le (by omega : 0<k)
  unfold threshold at hi
  have h := tail lo (by omega : scale k≤x)
  apply le_of_mul_le_mul_left _ (show 0<upper k from by omega)
  rw [←mul_assoc,mul_comm (upper k) 4]
  exact (mul_le_mul_of_nonneg_right hi (abs_nonneg _)).trans h

end Window.Turn
