import CleanPeaches.FiniteWindow

/-! Exact bounds from a pair of natural numerators for the signed error.
The kernel evaluates integer divisions. Each rounding goes upward, including
an extra unit for an exact division. No floating point or native oracle. -/

namespace CleanPeaches.FiniteRadius
open Finset

def gap (x y : ℕ) : ℕ := (x-y)+(y-x)

theorem gap_sq (x y : ℕ) : (gap x y : ℝ)^2 = ((x:ℝ)-y)^2 := by
  rcases le_total x y with h|h
  · rw [gap,Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h]
    ring
  · rw [gap,Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h]

def tick (P Q : ℕ → ℕ) (den scale i : ℕ) : ℕ :=
  scale * (gap (P (i+1)) (Q (i+1)))^2 / (den^2*(i+1)*(i+2)) + 1

def counter (P Q : ℕ → ℕ) (den scale : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => counter P Q den scale n + tick P Q den scale n

theorem counter_sum (P Q : ℕ → ℕ) (den scale n : ℕ) :
    counter P Q den scale n = ∑ i ∈ range n, tick P Q den scale i := by
  induction n with
  | zero => simp [counter]
  | succ n ih => rw [counter,ih,sum_range_succ]

theorem energy_cap {r : ResidueRow} {P Q : ℕ → ℕ} {den scale bound N paid : ℕ}
    (hd : 0 < den) (hs : 0 < scale)
    (reading : ∀ k, (den:ℚ) * (1 - r.value k) = (P k:ℚ) - (Q k:ℚ))
    (cap : ∀ k, gap (P k) (Q k) ≤ bound)
    (receipt : counter P Q den scale N ≤ paid) :
    r.energy ≤ (paid:ℝ) / scale + ((bound:ℝ)/den)^2 / ((N:ℝ)+1) := by
  have addr (i : ℕ) :
      (r.cellCharge i : ℝ) =
        (gap (P (i+1)) (Q (i+1)) : ℝ)^2 / ((den:ℝ)^2*(i+1)*(i+2)) := by
    have eq := congrArg (fun t : ℚ ↦ (t:ℝ)) (reading (i+1))
    push_cast at eq
    rw [gap_sq,← eq, ResidueRow.cellCharge]
    push_cast
    have dpos : (0:ℝ) < den := by positivity
    field_simp
  have single (i : ℕ) :
      (scale:ℝ) * (r.cellCharge i : ℝ) ≤ (tick P Q den scale i:ℝ) := by
    rw [addr,← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    have h := Nat.lt_mul_div_succ
      (scale*(gap (P (i+1)) (Q (i+1)))^2)
      (by positivity : 0 < den^2*(i+1)*(i+2))
    rw [mul_comm (tick P Q den scale i : ℝ)]
    unfold tick
    exact_mod_cast h.le
  have head : (∑ i ∈ range N, (r.cellCharge i : ℝ)) ≤ (paid:ℝ)/scale := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm, mul_sum]
    apply (sum_le_sum (fun i _ ↦ single i)).trans
    rw [← Nat.cast_sum, ← counter_sum]
    exact_mod_cast receipt
  have tail (i : ℕ) :
      -(((bound:ℝ)/den)^2 / (((i:ℝ)+1)*(i+2))) ≤ -(r.cellCharge i : ℝ) := by
    rw [addr,div_pow,div_div]
    apply neg_le_neg
    rw [← mul_assoc ((den:ℝ)^2)]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (cap _)) 2) (by positivity)
  have h := tail_lower r.hasSum_cellCharges.neg tail N
  simp only [sum_neg_distrib] at h
  linarith only [head,h]

/-- A finite witness gives a zero-free region with a genuine height bound.
A single cutoff never supplies all heights. -/
theorem region {r : ResidueRow} {H : ℕ} (fit : r.FitsThrough H)
    {s : ℂ} (hs : 1/2 < s.re) (offPole : s ≠ 1)
    (paid : r.energy * ‖s‖^2 < (2*s.re-1)*((H:ℝ)+1)^(2*s.re-1)) :
    riemannZeta s ≠ 0 := by
  intro hz
  have lower := r.energy_lower_bound fit hs offPole hz
  have hzero : s ≠ 0 := Complex.ne_zero_of_re_pos (by linarith)
  have hn : 0 < ‖s‖ := norm_pos_iff.mpr hzero
  rw [norm_div,norm_one,div_pow,one_pow] at lower
  apply paid.not_ge
  convert mul_le_mul_of_nonneg_right lower (sq_nonneg ‖s‖) using 1
  field_simp

theorem quarter {r : ResidueRow} {H : ℕ} (fit : r.FitsThrough H)
    {s : ℂ} (hs : 3/4 ≤ s.re) (offPole : s ≠ 1)
    {R : ℝ} (radius : ‖s‖ ≤ R) {U : ℝ} (cap : r.energy ≤ U)
    (strict : (2 * U * R^2)^2 < (H:ℝ)+1) : riemannZeta s ≠ 0 := by
  apply region fit (by linarith) offPole
  have hroot : 2 * U * R^2 < Real.sqrt ((H:ℝ)+1) := Real.lt_sqrt_of_sq_lt strict
  have uu : 0 ≤ U := le_trans (show 0 ≤ r.energy from sq_nonneg _) cap
  have left := mul_le_mul cap (pow_le_pow_left₀ (norm_nonneg _) radius 2) (sq_nonneg _) uu
  have right := Real.rpow_le_rpow_of_exponent_le
    (show 1 ≤ (H:ℝ)+1 by simp) (show (1:ℝ)/2 ≤ 2*s.re-1 by linarith)
  rw [← Real.sqrt_eq_rpow] at right
  have floor := mul_le_mul (show (1:ℝ)/2 ≤ 2*s.re-1 by linarith) right
    (Real.sqrt_nonneg _) (by linarith)
  linarith only [left,hroot,floor]

end CleanPeaches.FiniteRadius
