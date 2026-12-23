import RunRemainder

noncomputable section
namespace Stripes.RunMass
open Finset

variable {ι : Type} {s : Finset ι} {w d : ι → ℕ} {A : ℤ} {q : ℕ}

def amount (s : Finset ι) (w d : ι → ℕ) : ℝ :=
  ∑ i ∈ s, (w i:ℝ)/2^d i

theorem common_grid (maximal : ∀ i ∈ s, d i ≤ q) :
    ∃ B : ℤ, amount s w d*2^q=(B:ℝ) := by
  refine ⟨∑ i ∈ s, (w i:ℤ)*2^(q-d i),?_⟩
  rw [amount,sum_mul,Int.cast_sum]
  apply sum_congr rfl
  intro i hi
  push_cast
  rw [div_mul_eq_mul_div]
  apply (div_eq_iff (by positivity)).mpr
  rw [mul_assoc,← pow_add,Nat.sub_add_cancel (maximal i hi)]

theorem grid_space (maximal : ∀ i ∈ s, d i ≤ q) (less : amount s w d < (A:ℝ)) :
    1/(2:ℝ)^q ≤ A-amount s w d := by
  obtain ⟨B,eq⟩ := common_grid (w:=w) maximal
  have far : (B:ℝ) < A*2^q := by rw [← eq];gcongr
  have big : B+1 ≤ A*2^q := Int.add_one_le_of_lt (by exact_mod_cast far)
  rw [div_le_iff₀ (by positivity),sub_mul,eq,le_sub_iff_add_le,add_comm]
  exact_mod_cast big

/-- If a finite sum of dyadic fractions is strictly below an integer,
    the total number of unit numerators controls how close it can be.
    Remove a summand with largest denominator exponent. The gap after
    adding it is at least that summand's grid unit. -/
theorem dyadic_space (s : Finset ι) (w d : ι → ℕ) (less : amount s w d < (A:ℝ)) :
    1 ≤ 2^(∑ i ∈ s, w i)*((A:ℝ)-amount s w d) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with empty|live
    · subst s
      simp [amount] at less ⊢
      exact_mod_cast (show (1:ℤ) ≤ A by omega)
    obtain ⟨i,mem,top⟩ := exists_max_image s d live
    have step : amount s w d=amount (s.erase i) w d+(w i:ℝ)/2^d i :=
      (sum_erase_add _ _ mem).symm
    have pos : 0 ≤ (w i:ℝ)/2^d i := by positivity
    have low : amount (s.erase i) w d < (A:ℝ) := by linarith
    have old := ih _ (erase_ssubset mem) low
    have unit := grid_space top less
    have spent := mul_le_mul_of_nonneg_left unit (by positivity : 0 ≤ (w i:ℝ))
    have scale : (w i:ℝ)+1 ≤ 2^w i := by exact_mod_cast (Nat.lt_two_pow_self (n:=w i))
    have left : (A:ℝ)-amount (s.erase i) w d ≤ 2^w i*((A:ℝ)-amount s w d) := by
      apply le_trans _ (mul_le_mul_of_nonneg_right scale (sub_nonneg.mpr less.le))
      rw [mul_one_div] at spent
      linarith
    rw [← sum_erase_add s w mem,pow_add,mul_assoc]
    exact old.trans (mul_le_mul_of_nonneg_left left (by positivity))

end Stripes.RunMass
