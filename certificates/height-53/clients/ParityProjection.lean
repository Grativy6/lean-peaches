import clients.ScaleDifference

/-! The signed difference has a telescoping first moment. This gives a
one-parameter least squares test even when the chosen coefficient need not
preserve the fit or the arithmetic balance of the original row. -/
namespace CleanPeaches.ParityProjection
open Finset ScaleDifference TailCancellation PaidWindow

def bit (H k : ℕ) : ℚ := ((k/(H+1) % 2 : ℕ) : ℚ)

theorem cases_bit (H k : ℕ) : bit H k = 0 ∨ bit H k = 1 := by
  rcases Nat.mod_two_eq_zero_or_one (k/(H+1)) with h|h <;> simp [bit,h]

theorem lap_bit (H k : ℕ) :
    TwoReadings.laps H k - 2 * TwoReadings.laps H (k/2) = bit H k := by
  have eq : k/2/(H+1) = k/(H+1)/2 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm 2]
  unfold TwoReadings.laps bit
  rw [eq]
  have h : ((k/(H+1)%2:ℕ):ℚ) + 2*((k/(H+1)/2:ℕ):ℚ) = ((k/(H+1):ℕ):ℚ) := by
    exact_mod_cast Nat.mod_add_div (k/(H+1)) 2
  linarith only [h]

/-- In the adjusted part of the original two-reading reconstruction, each
offset now has coefficient zero or one at every scale. -/
theorem adjusted_change {H k : ℕ} (pos : 0 < H) (hk : 2 ≤ k) :
    let A := TwoReadings.adjusted H (2*H+1)
    let B := TwoReadings.adjusted H (2*H+2)
    TwoReadings.adjusted H k - 2 * TwoReadings.adjusted H (k/2) =
      bit H k * (B-A) + bit (2*H) k * (2*A-B) := by
  dsimp only
  rw [TwoReadings.split_error H k (by omega), TwoReadings.split_error H (k/2) (by omega),
    ← lap_bit, ← lap_bit, (TwoReadings.recover pos).1, (TwoReadings.recover pos).2]
  ring

def moment (f : ℕ → ℚ) (N : ℕ) : ℚ := ∑ i ∈ range N, f (i+1) * weight i

theorem parent_moment (r : ResidueRow) (N : ℕ) :
    moment (parent r) (2*N+1) = moment (error r) N := by
  induction N with
  | zero => simp [moment,parent,error]
  | succ n ih =>
    unfold moment at *
    rw [show 2*(n+1)+1 = (2*n+1+1)+1 by omega, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    simp only [parent, show (2*n+1+1)/2 = n+1 by omega,
      show (2*n+1+1+1)/2 = n+1 by omega, show 2*n+1+1 = 2*n+2 by omega]
    linear_combination 2 * error r (n+1) * widths n

theorem first_moment (r : ResidueRow) (N : ℕ) :
    moment (change r) (2*N+1) = moment (error r) (2*N+1) - moment (error r) N := by
  rw [← parent_moment r N]
  simp only [moment, change, sub_mul, sum_sub_distrib]

def beyond (H k : ℕ) : ℚ := if H < k then 1 else 0

theorem width_after {H T : ℕ} (h : H ≤ T) :
    moment (beyond H) T = 1 / ((H:ℚ)+1) - 1 / ((T:ℚ)+1) := by
  induction T, h using Nat.le_induction with
  | base =>
    rw [sub_self]
    apply sum_eq_zero
    intro i hi
    have h := mem_range.mp hi
    simp [beyond,show ¬ H < i+1 by omega]
  | succ n hn ih =>
    unfold moment at *
    rw [sum_range_succ, ih, beyond, ite_eq_left (by omega)]
    unfold weight
    push_cast
    field_simp
    ring

/-- A binary correction is fully active on the first band. Its contribution
on that band pays for every later band up to the right endpoint. -/
theorem pointwise {H k : ℕ} {z : ℚ} (early : k ≤ H → z = 0) (c : ℚ) :
    z^2 ≤ 2 * (z - c * bit H k)^2 + 2*c*z +
      c^2 * (2 * beyond (2*H+1) k - beyond H k) := by
  unfold beyond
  by_cases small : k ≤ H
  · rw [early small, ite_eq_right (by omega), ite_eq_right (by omega)]
    nlinarith only [sq_nonneg (0 - c * bit H k)]
  rw [ite_eq_left (show H < k by omega)]
  by_cases first : k ≤ 2*H+1
  · have one : k/(H+1) = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [ite_eq_right (by omega), bit, one]
    norm_num
    nlinarith only [sq_nonneg (z-c)]
  rw [ite_eq_left (by omega)]
  rcases cases_bit H k with h|h
  · rw [h]
    nlinarith only [sq_nonneg (z+c)]
  · rw [h]
    nlinarith only [sq_nonneg (z-c),sq_nonneg c]

theorem improve {r : ResidueRow} {H N : ℕ} (fit : r.FitsThrough H) (hn : H ≤ N) (c : ℚ) :
    charge (change r) (2*N+1) ≤
      2 * charge (fun k ↦ change r k - c * bit H k) (2*N+1) +
      2*c * moment (change r) (2*N+1) - c^2 / (2*((N:ℚ)+1)) := by
  let T := 2*N+1
  have early (k : ℕ) (hk : 0 < k) (small : k ≤ H) : change r k = 0 := by
    have good : error r (k/2) = 0 := by
      by_cases h : k/2 = 0
      · simp [error,h]
      · simp [error,h,fit _ (by omega : 0 < k/2) (by omega)]
    rw [change,parent,good,error,ite_eq_right hk.ne',fit k hk small]
    ring
  have mass : 2 * moment (beyond (2*H+1)) T - moment (beyond H) T =
      -(1/(2*((N:ℚ)+1))) := by
    rw [width_after (by dsimp [T]; omega),width_after (by dsimp [T]; omega)]
    dsimp [T]
    push_cast
    field_simp
    ring
  have sum : charge (change r) T ≤
      2 * charge (fun k ↦ change r k - c * bit H k) T +
      2*c * moment (change r) T +
      c^2 * (2 * moment (beyond (2*H+1)) T - moment (beyond H) T) := by
    unfold charge moment
    simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have h := mul_le_mul_of_nonneg_right (pointwise (early (i+1) (by omega)) c)
      (show 0 ≤ weight i by unfold weight; positivity)
    linarith only [h]
  rw [mass] at sum
  dsimp only [T] at sum
  convert sum using 1
  ring

/-- A signed endpoint term in the projection is paid for by the original
squared error on the shell (N,2N+1]. -/
theorem endpoint (f : ℕ → ℚ) (c : ℚ) (N : ℕ) :
    2*c * (moment f (2*N+1) - moment f N) - c^2 / (2*((N:ℚ)+1)) ≤
      charge f (2*N+1) - charge f N := by
  have mono : Monotone (fun n : ℕ ↦
      charge f n - 2*c * moment f n - c^2/((n:ℚ)+1)) := by
    apply monotone_nat_of_le_succ
    intro i
    have interval : c^2/((i:ℚ)+1) - c^2/(((i+1:ℕ):ℚ)+1) = c^2 * weight i := by
      unfold weight
      push_cast
      field_simp
      ring
    unfold charge moment
    rw [sum_range_succ,sum_range_succ]
    linarith only [interval,
      mul_nonneg (sq_nonneg (f (i+1) - c)) (show 0 ≤ weight i by unfold weight; positivity)]
  have gap : c^2/((N:ℚ)+1) - c^2/(((2*N+1:ℕ):ℚ)+1) = c^2 / (2*((N:ℚ)+1)) := by
    push_cast
    field_simp
    ring
  have upper := mono (show N ≤ 2*N+1 by omega)
  dsimp only at upper
  linarith only [upper,gap]

/-- The coefficient can be optimized separately for each finite test.
The actual fitted row is unchanged. -/
theorem projection {r : ResidueRow} {H N : ℕ} (fit : r.FitsThrough H) (hn : H ≤ N) (c : ℚ) :
    charge (change r) (2*N+1) ≤
      2 * charge (fun k ↦ change r k - c * bit H k) (2*N+1) +
      (through r (2*N+1) - through r N) := by
  have h := improve fit hn c
  rw [first_moment] at h
  have top := endpoint (error r) c N
  rw [original,original] at top
  linarith only [h,top]

def trial (r : ResidueRow) (H : ℕ) (c : ℚ) : ℚ :=
  charge (fun k ↦ change r k - c * bit H k) (2 * r.window H + 1)

theorem cost_le {r : ResidueRow} {H : ℕ} (fit : r.FitsThrough H) (c : ℚ) :
    cost r H ≤ 2 * trial r H c + 1 := by
  have h := projection fit (show H ≤ r.window H from le_max_left ..) c
  have tail := through_le r (2 * r.window H + 1) H
  change through r _ ≤ through r (r.window H) + 1 at tail
  unfold cost trial
  linarith only [h,tail]

theorem bill_le {r : ResidueRow} {H : ℕ} (fit : r.FitsThrough H) (c : ℚ) :
    r.bill H ≤ 12 * trial r H c + 9 := by
  linarith only [(ScaleDifference.compare r H).1,cost_le fit c]

/-- A free signed offset in the difference test does not change the subpower
criterion. In particular, optimizing this scalar alone cannot suffice to
improve a growth exponent over the unoptimized difference costs. -/
def FreeBudget : Prop :=
  ∀ m : ℕ, 0 < m → ∀ K : ℕ, ∃ (H : ℕ) (r : ResidueRow) (c : ℚ),
    K ≤ H ∧ r.FitsThrough H ∧ (trial r H c)^m ≤ (H:ℚ)+1

theorem free_iff : FreeBudget ↔ FiniteWindowBudget := by
  rw [← budget_iff]
  constructor
  · intro h m hm K
    obtain ⟨H,r,c,late,fit,paid⟩ := h (2*m) (by omega) (max K (9^(2*m)))
    have nonneg : 0 ≤ trial r H c := charge_nonneg ..
    have bound : cost r H ≤ 6 * trial r H c + 3 := by
      linarith only [nonneg,cost_le fit c]
    exact ⟨H,r,le_trans (le_max_left _ _) late,fit,
      absorb (charge_nonneg ..) bound ((le_max_right _ _).trans late) paid⟩
  · intro h m hm K
    obtain ⟨H,r,late,fit,paid⟩ := h m hm K
    refine ⟨H,r,0,late,fit,?_⟩
    simpa only [trial,zero_mul,sub_zero,cost] using paid

theorem rh_of_free (h : FreeBudget) : _root_.RiemannHypothesis :=
  rh_of_finite_windows (free_iff.mp h)

end CleanPeaches.ParityProjection
