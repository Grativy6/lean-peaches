import DyadicSpace

noncomputable section
namespace Stripes.RunMass
open Finset

variable {N b : ℕ}

def numer (b : ℕ) (i : Index) := b*rate i.fst i.snd
def exponent (i : Index) := depth i.fst i.snd

theorem scaled (N b : ℕ) : amount (indices N) (numer b) exponent = b*subtotal N := by
  rw [amount,by_index,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [term,numer,exponent,Nat.cast_mul,mul_div_assoc]

theorem total_weights (N b : ℕ) :
    (∑ i ∈ indices N, numer b i) ≤ N^2*(b*6) := by
  have bound := sum_le_card_nsmul (indices N) (numer b) (b*6)
    (fun i mem => Nat.mul_le_mul_left b (small_rate mem))
  rw [smul_eq_mul] at bound
  exact bound.trans (Nat.mul_le_mul_right _ (size_bound N))

theorem cubic (large : 16 ≤ N) : N^3 < 2^(N-2) := by
  induction N,large using Nat.le_induction with
  | base => decide
  | succ n late ih =>
    rw [show n+1-2=n-2+1 by omega,pow_succ]
    apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_right ih (by decide))
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le late
    nlinarith

theorem price_gap (large : 8*b+16 ≤ N) :
    (∑ i ∈ indices N, numer b i)+b < 2^(N-2) := by
  have cap := total_weights N b
  apply lt_of_le_of_lt _ (cubic (by omega))
  have more := Nat.mul_le_mul_left (N^2) large
  have extra : 1 ≤ N^2 := one_le_pow₀ (by omega : 1 ≤ N)
  nlinarith only [more,cap,Nat.mul_le_mul_left b extra]

theorem small_tail (large : 8*b+16 ≤ N) :
    2^(∑ i ∈ indices N, numer b i)*((b:ℝ)*tolerance N) < 1 := by
  unfold tolerance
  rw [mul_one_div,← mul_div_assoc,div_lt_one (by positivity)]
  have lo : (b:ℝ) ≤ 2^b := by exact_mod_cast (Nat.lt_two_pow_self (n:=b)).le
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left lo (by positivity))
  rw [← pow_add]
  exact pow_lt_pow_right₀ (by norm_num) (price_gap large)

theorem no_ratio (A : ℤ) (pos : 0 < b) :
    mass ≠ (A:ℝ)/b := by
  intro eq
  have bp : 0 < (b:ℝ) := by exact_mod_cast pos
  have exact : (A:ℝ)=b*mass := by
    rw [eq,mul_div_cancel₀ _ bp.ne']
  let N := 8*b+16
  obtain ⟨lower,upper⟩ := precise (by unfold N;omega : 10 ≤ N)
  have below : amount (indices N) (numer b) exponent < (A:ℝ) := by
    rw [scaled,exact]
    exact mul_lt_mul_of_pos_left lower bp
  have bound : (A:ℝ)-amount (indices N) (numer b) exponent ≤ b*tolerance N := by
    rw [scaled,exact,← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith) bp.le
  have small := small_tail (by unfold N;omega : 8*b+16 ≤ N)
  exact (not_le.mpr small) ((dyadic_space _ _ _ below).trans
    (mul_le_mul_of_nonneg_left bound (by positivity)))

/-- Irrationality concerns the disjoint contributions from the
    declared address family. Other branches can lose independently. -/
theorem irrational_mass : Irrational mass := by
  rintro ⟨q,eq⟩
  exact no_ratio q.num q.den_pos (eq.symm.trans (Rat.cast_def q))

end Stripes.RunMass
