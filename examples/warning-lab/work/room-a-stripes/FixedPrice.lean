import FixedInterpolation

noncomputable section
namespace Stripes.Fixed
open Center Polynomial Finset

variable {n j : ℕ} {h r s a b : ℤ} {x y : ℚ} {p q : ℚ[X]}

theorem zero_high (h : ℤ) : High (0:ℚ) h := Or.inl rfl

theorem one_cost : Exact (1:ℚ) 0 := ⟨one_ne_zero,by simp⟩

theorem power_exact (cost : Exact x h) (n : ℕ) : Exact (x^n) (n*h) := by
  induction n with
  | zero => simpa using one_cost
  | succ n ih =>
    rw [pow_succ,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact ih.mul cost

theorem power_high (cost : High x h) (n : ℕ) : High (x^n) (n*h) := by
  induction n with
  | zero => simpa using one_cost.high
  | succ n ih =>
    rw [pow_succ,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact ih.mul cost

theorem integer_high (n : ℤ) : High (n:ℚ) 0 := (Moments.high_int (h:=0)).mpr (by simp)

theorem shift_high (diff : High (x-y) a) (prev : High y a) : High x a := by
  simpa using diff.add prev

/-- At degree j a polynomial has order at least a - j*r. -/
def Costs (p : ℚ[X]) (a r : ℤ) : Prop := ∀ j : ℕ, High (p.coeff j) (a-j*r)

theorem Costs.relax (cost : Costs p a r) (lo : b ≤ a) (hi : r ≤ s) : Costs p b s := by
  intro j
  have := mul_le_mul_of_nonneg_left hi (Int.natCast_nonneg j)
  exact (cost j).of_le (by omega)

theorem cost_C (cost : High x a) (r : ℤ) : Costs (C x) a r := by
  intro j
  rw [coeff_C]
  split
  · subst j;simpa using cost
  exact zero_high _

theorem cost_X (r : ℤ) : Costs X r r := by
  intro j
  rw [coeff_X]
  split
  · subst j;simpa using one_cost.high
  exact zero_high _

theorem Costs.add (left : Costs p a r) (right : Costs q a r) : Costs (p+q) a r := by
  intro j
  rw [coeff_add]
  exact (left j).add (right j)

theorem Costs.sub (left : Costs p a r) (right : Costs q a r) : Costs (p-q) a r := by
  intro j
  rw [coeff_sub]
  exact (left j).sub (right j)

theorem Costs.mul (left : Costs p a r) (right : Costs q b r) : Costs (p*q) (a+b) r := by
  intro j
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply High.sum
  intro k mem
  have low := mem_range_succ_iff.mp mem
  convert (left k).mul (right (j-k)) using 1
  rw [Nat.cast_sub low]
  ring

theorem Costs.prod (left : Costs p 0 0) (right : Costs q 0 0) : Costs (p*q) 0 0 :=
  left.mul right

theorem Costs.unit (left : Costs p 0 0) (j : ℕ) : High (p.coeff j) 0 := by
  simpa using left j

theorem Costs.at_value (cost : Costs p a r) (value : High x r) :
    High (p.eval x) a := by
  rw [eval_eq_sum_range]
  apply High.sum
  intro j _
  exact ((cost j).mul (power_high value j)).of_le (by omega)

def cut (n : ℕ) (p : ℚ[X]) : ℚ[X] :=
  ∑ j ∈ range (n+1), C (p.coeff j)*X^j

theorem cut_coeff (p : ℚ[X]) (n j : ℕ) :
    (cut n p).coeff j=if j ≤ n then p.coeff j else 0 := by
  simp [cut]

theorem cut_top (p : ℚ[X]) (n : ℕ) : (cut n p).coeff n=p.coeff n := by
  simp [cut_coeff]

theorem cut_degree (p : ℚ[X]) (n : ℕ) : (cut n p).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j high
  rw [cut_coeff,ite_eq_right (by omega : ¬j ≤ n)]

theorem cut_eval (p : ℚ[X]) (x : ℚ) (n : ℕ) :
    (cut n p).eval x = ∑ j ∈ range (n+1), p.coeff j*x^j := by
  simp [cut,eval_finsetSum,eval_mul,eval_pow]

theorem tail_price (cost : Costs p a r) (value : High x h) (hi : r ≤ h) (n : ℕ) :
    High (p.eval x-(cut n p).eval x) (a+((n:ℤ)+1)*(h-r)) := by
  let d := max n p.natDegree
  have full : p.natDegree < d+1 := by unfold d;omega
  have sub : range (n+1) ⊆ range (d+1) := range_mono (by unfold d;omega)
  rw [eval_eq_sum_range' full,cut_eval,← sum_sdiff_eq_sub sub]
  apply High.sum
  intro j mem
  have extra := (mem_sdiff.mp mem).2
  rw [mem_range_succ_iff] at extra
  have step := mul_le_mul_of_nonneg_right (by omega : (n:ℤ)+1 ≤ j) (sub_nonneg.mpr hi)
  apply ((cost j).mul (power_high value j)).of_le
  linarith only [step]

end Stripes.Fixed
