import RunFraction

noncomputable section
namespace Stripes.RunMass
open Finset

variable {n N M : ℕ}

/-- An explicit absolute error, uniform in the later cutoff. -/
def tolerance (n : ℕ) : ℝ := 1/2^(2^(n-2):ℕ)

theorem spare (large : 10 ≤ n) : 8*(n-3) ≤ 2^((n+2)/2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases small : n ≤ 11
    · interval_cases n <;> decide
    have step := ih (n-2) (by omega) (by omega)
    rw [show (n+2)/2=(n-2+2)/2+1 by omega,pow_succ]
    omega

theorem decrease (large : 10 ≤ n) : 4*tolerance (n+1) ≤ tolerance n := by
  have high : 2 ≤ 2^(n-2) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ n-2)
  have eq : 2^(n+1-2)=2^(n-2)*2 := by rw [← pow_succ,show n-2+1=n+1-2 by omega]
  unfold tolerance
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  rw [show (4:ℝ)=(2:ℝ)^2 by norm_num,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem layer_bound (large : 10 ≤ n) : 4*layer n ≤ 3*tolerance n := by
  let q := 2^(n-2)+(n+2)/2
  have upper : layer n ≤ (n-3:ℕ)*(6/(2:ℝ)^q) := by
    unfold layer
    calc
      _ ≤ ∑ _p ∈ Ico 3 n, 6/(2:ℝ)^q := by
        apply sum_le_sum
        intro p hp
        obtain ⟨low,hi⟩ := mem_Ico.mp hp
        obtain ⟨small,_,size⟩ := span low hi
        exact div_le_div₀ (by norm_num) (by exact_mod_cast (show rate n p ≤ 6 by omega))
          (by positivity) (pow_le_pow_right₀ (by norm_num) small)
      _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
  apply (mul_le_mul_of_nonneg_left upper (by norm_num : (0:ℝ) ≤ 4)).trans
  unfold tolerance q
  rw [pow_add,← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,
      div_le_div_iff₀ (by positivity) (by positivity)]
  have hi : 8*((n-3:ℕ):ℝ) ≤ 2^((n+2)/2) := by exact_mod_cast spare large
  nlinarith only [mul_le_mul_of_nonneg_right hi
    (show (0:ℝ) ≤ 2^(2^(n-2):ℕ) by positivity)]

theorem nested (large : 10 ≤ n) :
    subtotal (n+1)+tolerance (n+1) ≤ subtotal n+tolerance n := by
  rw [subtotal,subtotal,sum_range_succ]
  linarith only [layer_bound large,decrease large]

theorem upper (large : 10 ≤ N) (M : ℕ) : subtotal M ≤ subtotal N+tolerance N := by
  rcases le_total M N with small|big
  · exact (monotone small).trans (le_add_of_nonneg_right (by unfold tolerance;positivity))
  have chain : subtotal M+tolerance M ≤ subtotal N+tolerance N := by
    induction M,big using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact (nested (large.trans hn)).trans ih
  exact (le_add_of_nonneg_right (by unfold tolerance;positivity : 0 ≤ tolerance M)).trans chain

def mass : ℝ := sSup (Set.range subtotal)

theorem below_mass (n : ℕ) : subtotal n ≤ mass := by
  have bounded : BddAbove (Set.range subtotal) := by
    refine ⟨subtotal 10+tolerance 10,?_⟩
    rintro _ ⟨m,rfl⟩
    exact upper le_rfl m
  exact le_csSup bounded (Set.mem_range_self _)

theorem precise (large : 10 ≤ n) :
    subtotal n < mass ∧ mass ≤ subtotal n+tolerance n := by
  refine ⟨(later (by omega : 4 ≤ n)).trans_le (below_mass _),?_⟩
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨m,rfl⟩
  exact upper large m

def firstFraction : ℝ :=
  22432784762672141807586079988935099189554745654021186201371582092422078797891 / 2^258

theorem enclosure : firstFraction < mass ∧ mass ≤ firstFraction+1/2^256 := by
  have eq := precise (by decide : 10 ≤ 10)
  rw [first_six] at eq
  exact eq

end Stripes.RunMass
