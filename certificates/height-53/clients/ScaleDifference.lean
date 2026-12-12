import clients.TwoReadings

/-! At the positive address k compare its error with twice the error at ⌊k/2⌋.
The missing parent of k = 1 has zero error by definition. This convention
makes the finite comparison valid even for rows that do not fit address one. -/

namespace CleanPeaches.ScaleDifference
open Finset PaidWindow TailCancellation
open ResidueRow (cellCharge)

def error (r : ResidueRow) (k : ℕ) : ℚ :=
  if k = 0 then 0 else 1 - r.value k

def parent (r : ResidueRow) (k : ℕ) : ℚ := 2 * error r (k/2)

def change (r : ResidueRow) (k : ℕ) : ℚ := error r k - parent r k

def charge (f : ℕ → ℚ) (N : ℕ) : ℚ := ∑ i ∈ range N, (f (i+1))^2 * weight i

def cost (r : ResidueRow) (H : ℕ) : ℚ := charge (change r) (2 * r.window H + 1)

theorem charge_nonneg (f : ℕ → ℚ) (N : ℕ) : 0 ≤ charge f N :=
  sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (by unfold weight; positivity)

theorem original (r : ResidueRow) (N : ℕ) : charge (error r) N = through r N := by
  unfold charge through
  apply sum_congr rfl
  intro i _
  simp [error, cellCharge, weight, div_eq_mul_inv]

theorem widths (n : ℕ) :
    weight (2*n+1) + weight (2*n+2) = weight n / 2 := by
  unfold weight
  push_cast
  field_simp
  ring

/-- The two child widths add to half the parent width. Doubling the reading
therefore doubles its total squared charge. Both children are essential. -/
theorem double (r : ResidueRow) (N : ℕ) :
    charge (parent r) (2*N+1) = 2 * charge (error r) N := by
  induction N with
  | zero => simp [charge,parent,error]
  | succ n ih =>
    unfold charge at *
    rw [show 2*(n+1)+1 = (2*n+1+1)+1 by omega, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    simp only [parent, show (2*n+1+1)/2 = n+1 by omega,
      show (2*n+1+1+1)/2 = n+1 by omega,
      show 2*n+1+1 = 2*n+2 by omega]
    linear_combination 4*(error r (n+1))^2 * widths n

theorem pair_bounds (r : ResidueRow) (N : ℕ) :
    2 * charge (parent r) N ≤ 3 * charge (error r) N + 6 * charge (change r) N ∧
    2 * charge (change r) N ≤ 6 * charge (error r) N + 3 * charge (parent r) N := by
  unfold charge
  simp only [mul_sum, ← sum_add_distrib]
  constructor
  · apply sum_le_sum
    intro i _
    have pos : 0 ≤ weight i := by unfold weight; positivity
    unfold change
    linarith only [mul_nonneg (sq_nonneg (3*error r (i+1) - 2*parent r (i+1))) pos]
  · apply sum_le_sum
    intro i _
    have pos : 0 ≤ weight i := by unfold weight; positivity
    unfold change
    linarith only [mul_nonneg (sq_nonneg (2*error r (i+1) + parent r (i+1))) pos]

theorem through_le_energy (r : ResidueRow) (N : ℕ) : (through r N : ℝ) ≤ r.energy := by
  rw [← r.hasSum_cellCharges.tsum_eq]
  unfold through
  push_cast
  exact r.hasSum_cellCharges.summable.sum_le_tsum _ (fun i _ ↦ by unfold cellCharge; positivity)

theorem through_le (r : ResidueRow) (N H : ℕ) : through r N ≤ r.bill H + 1 := by
  have h := (through_le_energy r N).trans (r.bill_encloses H).2
  exact_mod_cast h

/-- The same comparison works at the actual finite window of any row.
The additive three pays for the cells between W and 2W+1. -/
theorem compare (r : ResidueRow) (H : ℕ) :
    r.bill H ≤ 6 * cost r H + 3 ∧ cost r H ≤ 6 * r.bill H + 3 := by
  let W := r.window H
  have pair := pair_bounds r (2*W+1)
  rw [double, original, original] at pair
  have tail := through_le r (2*W+1) H
  change through r W ≤ 6 * charge (change r) (2*W+1) + 3 ∧
    charge (change r) (2*W+1) ≤ 6 * through r W + 3
  change through r (2*W+1) ≤ through r W + 1 at tail
  constructor <;> linarith only [pair.1, pair.2, tail]

/-- Request twice the desired power and a cutoff late enough to absorb the
constant. Neither the row nor its fitted prefix changes in the transfer. -/
theorem absorb {x y : ℚ} {H m : ℕ} (hx : 0 ≤ x) (bound : x ≤ 6*y + 3)
    (late : 9^(2*m) ≤ H) (paid : y^(2*m) ≤ (H:ℚ)+1) :
    x^m ≤ (H:ℚ)+1 := by
  have room : (9:ℚ)^(2*m) ≤ (H:ℚ)+1 := by
    have cast : (9:ℚ)^(2*m) ≤ (H:ℚ) := by exact_mod_cast late
    linarith
  have major : x ≤ 9 * max 1 y := by
    linarith only [bound, le_max_left (1:ℚ) y, le_max_right (1:ℚ) y]
  have hi : (max 1 y)^(2*m) ≤ (H:ℚ)+1 := by
    rcases le_total 1 y with h|h
    · rwa [max_eq_right h]
    · rw [max_eq_left h, one_pow]
      exact le_add_of_nonneg_left (by positivity)
  have h := pow_le_pow_left₀ hx major (2*m)
  rw [mul_pow] at h
  have cap := h.trans (mul_le_mul room hi (by positivity) (by positivity))
  rw [mul_comm 2 m, pow_mul, ← sq] at cap
  exact (sq_le_sq₀ (pow_nonneg hx m) (by positivity)).mp cap

def DifferenceBudget : Prop :=
  ∀ m : ℕ, 0 < m → ∀ K : ℕ, ∃ (H : ℕ) (r : ResidueRow),
    K ≤ H ∧ r.FitsThrough H ∧ (cost r H)^m ≤ (H:ℚ)+1

theorem budget_iff : DifferenceBudget ↔ FiniteWindowBudget := by
  constructor
  · intro h m hm K
    obtain ⟨H,r,late,fit,paid⟩ := h (2*m) (by omega) (max K (9^(2*m)))
    exact ⟨H,r,le_trans (le_max_left _ _) late,fit,
      absorb (r.bill_nonneg H) (compare r H).1 ((le_max_right _ _).trans late) paid⟩
  · intro h m hm K
    obtain ⟨H,r,late,fit,paid⟩ := h (2*m) (by omega) (max K (9^(2*m)))
    exact ⟨H,r,le_trans (le_max_left _ _) late,fit,
      absorb (charge_nonneg ..) (compare r H).2 ((le_max_right _ _).trans late) paid⟩

theorem rh_of_differences (h : DifferenceBudget) : _root_.RiemannHypothesis :=
  rh_of_finite_windows (budget_iff.mp h)

/-- For the three-quarter line the multiplicative constant is arbitrary,
but one constant has to work at arbitrarily late cutoffs. -/
theorem three_quarters {D : ℝ} (nonneg : 0 ≤ D)
    (test : ∀ K : ℕ, ∃ (H : ℕ) (r : ResidueRow),
       K ≤ H ∧ r.FitsThrough H ∧ (cost r H : ℝ)^2 ≤ D^2 * ((H:ℝ)+1))
    {s : ℂ} (hs : 3/4 < s.re) (offPole : s ≠ 1) : riemannZeta s ≠ 0 := by
  apply zeta_ne_zero_of_row_power (β:=1/2) _ (by linarith) (by linarith) offPole
  refine ⟨6 * D + 4, fun K ↦ ?_⟩
  obtain ⟨H,r,late,fit,paid⟩ := test K
  refine ⟨H,r,late,fit,(r.bill_encloses H).2.trans ?_⟩
  rw [← Real.sqrt_eq_rpow]
  have root : 1 ≤ Real.sqrt ((H:ℝ)+1) := by simp
  have diff : (cost r H : ℝ) ≤ D * Real.sqrt ((H:ℝ)+1) := by
    have nn : 0 ≤ (cost r H : ℝ) := Rat.cast_nonneg.mpr (charge_nonneg ..)
    apply (sq_le_sq₀ nn (by positivity)).mp
    rwa [mul_pow, Real.sq_sqrt (by positivity)]
  have le : (r.bill H : ℝ) ≤ 6 * (cost r H : ℝ) + 3 := by exact_mod_cast (compare r H).1
  linarith only [root,diff,le]

end CleanPeaches.ScaleDifference
