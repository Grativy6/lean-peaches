import OneMoreOrdinary

noncomputable section
namespace Stripes.OneMore
open Finset RunMass Filter Topology

variable {N b : ℕ}

def price (b : ℕ) (i : Index) := b*tally i.fst i.snd

theorem scaled_value (N b : ℕ) :
    amount (indices N) (price b) exponent=b*through N := by
  rw [amount,sum_index,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [price,Nat.cast_mul,mul_div_assoc]

theorem budget (large : 8*(2*b)+16 ≤ N) :
    2^(∑ i ∈ indices N, price b i)*((b:ℝ)*tolerance N) < 1 := by
  have high := small_tail large
  have le : (∑ i ∈ indices N, price b i) ≤ ∑ i ∈ indices N, numer (2*b) i := by
    apply sum_le_sum
    intro i hi
    obtain ⟨_,low,old⟩ := inside hi
    rw [price,numer,mul_comm 2 b,mul_assoc]
    exact Nat.mul_le_mul_left _ (weight_bounds low old).2.2.2
  refine lt_of_le_of_lt ?_ high
  apply mul_le_mul (pow_le_pow_right₀ (by norm_num) le)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : b ≤ 2*b)) (by unfold tolerance;positivity))
    (by unfold tolerance;positivity) (by positivity)

theorem excludes (A : ℤ) (pos : 0 < b) (wide : 8*(2*b)+16 ≤ N) : total ≠ (A:ℝ)/b := by
  intro eq
  have bp : 0 < (b:ℝ) := by exact_mod_cast pos
  have same : (A:ℝ)=b*total := by rw [eq,mul_div_cancel₀ _ bp.ne']
  obtain ⟨lo,hi⟩ := bounds (by omega : 10 ≤ N)
  have below : amount (indices N) (price b) exponent < (A:ℝ) := by
    rw [scaled_value,same]
    exact mul_lt_mul_of_pos_left lo bp
  have bound : (A:ℝ)-amount (indices N) (price b) exponent ≤ b*tolerance N := by
    rw [scaled_value,same,← mul_sub]
    exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hi) bp.le
  have small := budget wide
  exact (not_le.mpr small) ((dyadic_space _ _ _ below).trans
    (mul_le_mul_of_nonneg_left bound (by positivity)))

theorem irrational : Irrational total := by
  rintro ⟨q,eq⟩
  exact excludes q.num q.den_pos le_rfl (eq.symm.trans (Rat.cast_def q))

/-- Count transfers with an immediate loss on the next split in
    addition to direct losses. Later descendants are not included. -/
theorem limiting_rate :
    Tendsto (fun X : ℕ => ((OneMore.census X).card:ℝ)/X) atTop (𝓝 total) ∧
    Irrational total ∧ fraction < total ∧ total ≤ fraction+1/2^256 :=
  ⟨frequency,irrational,interval⟩

end Stripes.OneMore
