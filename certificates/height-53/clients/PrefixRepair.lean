import CleanPeaches.SixthCut
import Mathlib.Tactic

/-! Preserve a finite prefix while approaching the constant in the exact weighted norm.
The adjacent pair and finite row arithmetic are from Pang and Hearthline's Tail.lean.
Only these operations and one single-cell estimate are needed from the research desk. -/

noncomputable section
namespace CleanPeaches
namespace ResidueRow
open Finset

/-- Two labels just beyond the cutoff with cancelling slopes. -/
def invisiblePair (N : ℕ) : ResidueRow where
  support := {N + 1, N + 2}
  positive d hd := by
    simp only [mem_insert, mem_singleton] at hd
    omega
  weight d := if d.val = N + 1 then ((N + 1 : ℕ) : ℚ) else -((N + 2 : ℕ) : ℚ)

theorem invisiblePair_value (N k : ℕ) :
    (invisiblePair N).value k = ((k % (N + 1) : ℕ) : ℚ) - ((k % (N + 2) : ℕ) : ℚ) := by
  let f (d : ℕ) : ℚ := (if d = N + 1 then ((N + 1 : ℕ) : ℚ) else -((N + 2 : ℕ) : ℚ)) *
    (((k % d : ℕ) : ℚ) / d)
  change (∑ d : ↥({N + 1, N + 2} : Finset ℕ), f d.val) = _
  rw [sum_coe_sort, sum_insert (by simp), sum_singleton]
  simp [f, sub_eq_add_neg]
  field_simp
  ring

theorem invisiblePair_on_prefix {N k : ℕ} (hk : k ≤ N) : (invisiblePair N).value k = 0 := by
  rw [invisiblePair_value, Nat.mod_eq_of_lt (by omega : k < N + 1),
    Nat.mod_eq_of_lt (by omega : k < N + 2), sub_self]

theorem invisiblePair_at_next (N : ℕ) :
    (invisiblePair N).value (N + 1) = -((N + 1 : ℕ) : ℚ) := by
  rw [invisiblePair_value, Nat.mod_self, Nat.mod_eq_of_lt (by omega : N + 1 < N + 2)]
  simp

/-- A coefficient can be read on a larger board by assigning zero to unlisted labels. -/
def coeff (r : ResidueRow) (d : ℕ) : ℚ :=
  if h : d ∈ r.support then r.weight ⟨d, h⟩ else 0

theorem value_eq_sum_over (r : ResidueRow) (k : ℕ) {s : Finset ℕ} (hs : r.support ⊆ s) :
    r.value k = ∑ d ∈ s, r.coeff d * (((k % d : ℕ) : ℚ) / d) := by
  let f (d : ℕ) := r.coeff d * (((k % d : ℕ) : ℚ) / d)
  calc
    r.value k = ∑ d : ↥r.support, f d.val := by
      unfold value rowSum
      apply sum_congr rfl
      intro d _
      simp [f, coeff, d.property, smul_eq_mul]
    _ = ∑ d ∈ r.support, f d := sum_coe_sort _ _
    _ = ∑ d ∈ s, f d := sum_subset hs fun d _ hd ↦ by simp [f, coeff, hd]

/-- Add a multiple of a second row by combining the weights at the same physical label. -/
def addScaled (r t : ResidueRow) (c : ℚ) : ResidueRow where
  support := r.support ∪ t.support
  positive d hd := (mem_union.mp hd).elim (r.positive d) (t.positive d)
  weight d := r.coeff d.val + c * t.coeff d.val

theorem value_addScaled (r t : ResidueRow) (c : ℚ) (k : ℕ) :
    (r.addScaled t c).value k = r.value k + c * t.value k := by
  let s := r.support ∪ t.support
  rw [r.value_eq_sum_over k (s := s) subset_union_left,
    t.value_eq_sum_over k (s := s) subset_union_right, mul_sum, ← sum_add_distrib]
  rw [(r.addScaled t c).value_eq_sum_over k (s := s) (by rfl)]
  apply sum_congr rfl
  intro d hd
  have h : d ∈ (r.addScaled t c).support := hd
  have combined : (r.addScaled t c).coeff d = r.coeff d + c * t.coeff d := by
    rw [coeff, dite_eq_left h]
    rfl
  rw [combined]
  ring

private theorem single_cell_cost (r : ResidueRow) (N : ℕ) :
    (1 - (r.value (N + 1) : ℝ)) ^ 2 / (((N : ℝ) + 1) * ((N : ℝ) + 2)) ≤ r.energy := by
  calc
    _ = (r.cellCharge N : ℝ) := by simp [cellCharge]
    _ = ∑ i ∈ ({N} : Finset ℕ), (r.cellCharge i : ℝ) := by simp
    _ ≤ ∑' i : ℕ, (r.cellCharge i : ℝ) := r.hasSum_cellCharges.summable.sum_le_tsum _
      (fun i _ ↦ by unfold cellCharge; positivity)
    _ = r.energy := r.hasSum_cellCharges.tsum_eq

theorem pair_abs_le (N k : ℕ) : |(invisiblePair N).value k| ≤ ((N+1 : ℕ) : ℚ) := by
  rw [invisiblePair_value, abs_le]
  have a : ((k % (N+1) : ℕ) : ℚ) ≤ ((N+1 : ℕ) : ℚ) := by exact_mod_cast (Nat.mod_lt k (Nat.succ_pos N)).le
  have b : ((k % (N+2) : ℕ) : ℚ) ≤ ((N+1 : ℕ) : ℚ) := by exact_mod_cast Nat.le_of_lt_succ (Nat.mod_lt k (by omega : 0 < N+2))
  constructor <;> linarith [Nat.cast_nonneg (α:=ℚ) (k%(N+1)), Nat.cast_nonneg (α:=ℚ) (k%(N+2))]

/-- The two new labels repair address N+1 and preserve all N earlier addresses.
The multiplicative price is finite and depends only on the address. -/
theorem repair_next (r : ResidueRow) (N : ℕ) (fit : r.FitsThrough N) :
    ∃ v : ResidueRow, v.FitsThrough (N+1) ∧
      v.energy ≤ (2 + 2*((N:ℝ)+1)*(N+2)) * r.energy := by
  let q : ℚ := ((N+1 : ℕ) : ℚ)
  let c : ℚ := (r.value (N+1)-1)/q
  let p := invisiblePair N
  let v := r.addScaled p c
  have hq : 0 < q := by dsimp [q]; positivity
  have cq : c*q = r.value (N+1)-1 := div_mul_cancel₀ _ hq.ne'
  refine ⟨v,?_,?_⟩
  · intro k hk hkn
    rw [show v.value k = r.value k + c * p.value k from value_addScaled ..]
    by_cases old : k ≤ N
    · rw [invisiblePair_on_prefix old,fit _ hk old,mul_zero,add_zero]
    · have atNext : k = N+1 := by omega
      subst k
      rw [invisiblePair_at_next]
      change r.value (N+1) + c * -q = 1
      linarith
  have shift (k : ℕ) : |c * p.value k| ≤ |1-r.value (N+1)| := by
    rw [abs_mul,abs_sub_comm (1:ℚ)]
    calc
      _ ≤ |c| * q := mul_le_mul_of_nonneg_left (pair_abs_le N k) (abs_nonneg _)
      _ = |c*q| := by rw [abs_mul,abs_of_pos hq]
      _ = _ := congrArg abs cq
  have sq (k : ℕ) : (1-v.value k)^2 ≤ 2*(1-r.value k)^2 + 2*(1-r.value (N+1))^2 := by
    rw [show v.value k = r.value k + c * p.value k from value_addScaled ..]
    have h := pow_le_pow_left₀ (abs_nonneg _) (shift k) 2
    simp only [sq_abs] at h
    nlinarith only [h, sq_nonneg ((1-r.value k) + c*p.value k)]
  let D : ℚ := 2*(1-r.value (N+1))^2
  have lower (i : ℕ) : -((D:ℝ) / (((i:ℝ)+1)*(i+2))) ≤
      (2:ℝ)*(r.cellCharge i : ℝ)-(v.cellCharge i : ℝ) := by
    have den : 0 < ((i:ℚ)+1)*(i+2) := by positivity
    have estimate : -(D/(((i:ℚ)+1)*(i+2))) ≤ 2*r.cellCharge i - v.cellCharge i := by
      unfold cellCharge
      field_simp
      dsimp [D]
      linarith only [sq (i+1)]
    exact_mod_cast estimate
  have ser := (r.hasSum_cellCharges.mul_left (2:ℝ)).sub v.hasSum_cellCharges
  have total := tail_lower ser lower 0
  simp only [range_zero,sum_empty,Nat.cast_zero,zero_add,div_one,zero_sub] at total
  have paid := (div_le_iff₀ (by positivity : 0 < ((N:ℝ)+1)*(N+2))).mp (single_cell_cost r N)
  have dcast : (D:ℝ) = 2 * (1-(r.value (N+1):ℝ))^2 := by simp [D]
  rw [dcast] at total
  linarith

end ResidueRow

/-- Approximation of the constant in the weighted norm by finite rational rows.
The energy is the square of that norm. -/
def ArbitrarilySmallEnergy : Prop := ∀ ε : ℝ, 0 < ε → ∃ r : ResidueRow, r.energy < ε

/-- Fix H before requesting the accuracy. Successive finite repairs preserve
arbitrarily small energy. No bound uniform in H on the repair operator is assumed. -/
theorem exact_prefix_iff_approximation :
    (∀ H : ℕ, ∀ ε : ℝ, 0 < ε → ∃ r : ResidueRow, r.FitsThrough H ∧ r.energy < ε) ↔
      ArbitrarilySmallEnergy := by
  constructor
  · intro exactFit ε pos
    obtain ⟨r,_,price⟩ := exactFit 0 ε pos
    exact ⟨r,price⟩
  · intro approx H
    induction H with
    | zero =>
      intro ε pos
      obtain ⟨r,small⟩ := approx ε pos
      exact ⟨r,fun k hk hk0 ↦ by omega,small⟩
    | succ N ih =>
      intro ε pos
      let C : ℝ := 2 + 2*((N:ℝ)+1)*(N+2)
      have hp : 0 < C := by dsimp [C]; positivity
      obtain ⟨r,fits,small⟩ := ih (ε/C) (div_pos pos hp)
      obtain ⟨v,fit,cost⟩ := r.repair_next N fits
      change v.energy ≤ C * r.energy at cost
      rw [mul_comm C] at cost
      exact ⟨v,fit,cost.trans_lt ((lt_div_iff₀ hp).mp small)⟩

/-- One repaired row per cutoff passes every positive integral power simultaneously. -/
theorem all_powers_at_each_cutoff (approx : ArbitrarilySmallEnergy) (H : ℕ) :
    ∃ r : ResidueRow, r.FitsThrough H ∧ ∀ m : ℕ, (r.bill H)^m ≤ (H:ℚ)+1 := by
  obtain ⟨r,fit,small⟩ := exact_prefix_iff_approximation.mpr approx H 1 zero_lt_one
  have s : (r.bill H : ℝ) < 1 := ((r.bill_encloses H).1).trans_lt small
  have uq : r.bill H ≤ 1 := by exact_mod_cast s.le
  refine ⟨r,fit,fun m ↦ (pow_le_one₀ (r.bill_nonneg H) uq).trans ?_⟩
  linarith [Nat.cast_nonneg (α:=ℚ) H]

theorem finite_windows_of_approximation (approx : ArbitrarilySmallEnergy) : FiniteWindowBudget := by
  intro m _ K
  obtain ⟨r,fits,paid⟩ := all_powers_at_each_cutoff approx K
  exact ⟨K,r,le_rfl,fits,paid m⟩

/-- The published density theorem fits exactly here. Its RH-to-density direction
is an explicit input in Lean. The finite-window-to-RH direction is proved in the core. -/
theorem finite_windows_iff_rh_of_density
    (density_of_rh : _root_.RiemannHypothesis → ArbitrarilySmallEnergy) :
    FiniteWindowBudget ↔ _root_.RiemannHypothesis :=
  ⟨rh_of_finite_windows, fun rh ↦ finite_windows_of_approximation (density_of_rh rh)⟩

/-- Convexity of the squared error, summed over all addresses. -/
theorem ResidueRow.energy_midpoint_le (center left right : ResidueRow)
    (mid : ∀ k, 2*center.value k = left.value k + right.value k) :
    2*center.energy ≤ left.energy + right.energy := by
  apply hasSum_le _ (center.hasSum_cellCharges.mul_left (2 : ℝ))
    (left.hasSum_cellCharges.add right.hasSum_cellCharges)
  intro i
  have cell : 2*center.cellCharge i ≤ left.cellCharge i + right.cellCharge i := by
    unfold cellCharge
    rw [← mul_div_assoc, ← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [show center.value (i+1) = (left.value (i+1) + right.value (i+1))/2 by
      linarith only [mid (i+1)]]
    nlinarith only [sq_nonneg (left.value (i+1) - right.value (i+1))]
  simpa using (Rat.cast_le (K := ℝ)).2 cell

/-- On the actual sixth refit line, exactly fixing cell seven strictly raises
the whole energy. This falsifies monotone repair as an induction invariant. -/
theorem seventh_repair_raises_energy :
    (SixthCut.row 0).FitsThrough 6 ∧ (SixthCut.row 0).value 7 = 16/15 ∧
    (SixthCut.row 1).FitsThrough 7 ∧
    (SixthCut.row 0).energy + 1/10000 < (SixthCut.row 1).energy := by
  refine ⟨SixthCut.fits _, by norm_num [SixthCut.reading,SixthCut.start,SixthCut.step], ?_, ?_⟩
  · intro k hk h7
    by_cases h6 : k ≤ 6
    · exact SixthCut.fits _ k hk h6
    · have : k = 7 := by omega
      subst k
      norm_num [SixthCut.reading,SixthCut.start,SixthCut.step]
  · have midpoint := ResidueRow.energy_midpoint_le (SixthCut.row 0) (SixthCut.row (-1))
        (SixthCut.row 1) (fun k ↦ by simp only [SixthCut.reading]; ring)
    linarith only [midpoint,SixthCut.reverse_improves]

namespace ResidueRow
open Finset

/-- Count whole units of saving at each address, rounding down even when the saving
is negative. The sum stays integral at any chosen precision. -/
def gainUnits (gain : ℕ → ℚ) (scale cells : ℕ) : ℤ :=
  ∑ i ∈ range cells, ⌊(scale : ℚ) * (gain (i+1) / (((i : ℚ)+1)*(i+2)))⌋

/-- A finite lower bound on the difference of two complete energies. The caller
supplies the signed difference of the squared errors and its uniform lower bound. -/
theorem energy_gain_lower (before after : ResidueRow) (gain : ℕ → ℚ)
    (reading : ∀ k, gain k = (1-before.value k)^2 - (1-after.value k)^2)
    (loss : ℚ) (lower : ∀ k, -loss ≤ gain k) (scale cells : ℕ) (hs : 0 < scale) :
    (gainUnits gain scale cells : ℝ) / scale - (loss : ℝ) / (cells+1) ≤
      before.energy - after.energy := by
  let charge (i : ℕ) : ℚ := gain (i+1) / (((i : ℚ)+1)*(i+2))
  have cell (i : ℕ) : before.cellCharge i - after.cellCharge i = charge i := by
    dsimp only [charge]
    rw [reading, sub_div]
    rfl
  have total : HasSum (fun i ↦ (charge i : ℝ)) (before.energy - after.energy) := by
    apply (before.hasSum_cellCharges.sub after.hasSum_cellCharges).congr_fun
    intro i
    simpa only [Pi.sub_apply, ← Rat.cast_sub] using
      (congrArg (fun q : ℚ ↦ (q : ℝ)) (cell i)).symm
  have tail (i : ℕ) : -((loss : ℝ) / (((i : ℝ)+1)*(i+2))) ≤ (charge i : ℝ) := by
    have h := div_le_div_of_nonneg_right (lower (i+1))
      (by positivity : (0 : ℚ) ≤ ((i : ℚ)+1)*(i+2))
    dsimp [charge]
    exact_mod_cast (by simpa only [neg_div] using h :
      -(loss / (((i : ℚ)+1)*(i+2))) ≤ gain (i+1) / (((i : ℚ)+1)*(i+2)))
  have head : (gainUnits gain scale cells : ℝ) / scale ≤
      ∑ i ∈ range cells, (charge i : ℝ) := by
    apply (div_le_iff₀ (by exact_mod_cast hs : (0 : ℝ) < scale)).2
    rw [mul_comm, mul_sum]
    change ((∑ i ∈ range cells, ⌊(scale : ℚ) * charge i⌋ : ℤ) : ℝ) ≤ _
    rw [Int.cast_sum]
    apply sum_le_sum
    intro i _
    simpa only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] using
      (Rat.cast_le (K := ℝ)).2 (Int.floor_le ((scale : ℚ) * charge i))
  exact (sub_le_sub_right head _).trans (tail_lower total tail cells)

end ResidueRow

namespace SeventhTail
open SixthCut

/-- Apply any rational amount of the label 10/11 correction to the direct seventh repair. -/
def adjusted (amount : ℚ) : ResidueRow :=
  (row 1).addScaled (ResidueRow.invisiblePair 9) amount

theorem preserved (amount : ℚ) {k : ℕ} (hk : k ≤ 9) :
    (adjusted amount).value k = (row 1).value k := by
  simp [adjusted, ResidueRow.value_addScaled, ResidueRow.invisiblePair_on_prefix hk]

theorem fits_seven (amount : ℚ) : (adjusted amount).FitsThrough 7 :=
  fun k hk h7 ↦ (preserved amount (by omega : k ≤ 9)).trans
    (seventh_repair_raises_energy.2.2.1 k hk h7)

theorem tenth_reading (amount : ℚ) : (adjusted amount).value 10 = 8/105 - 10*amount := by
  rw [adjusted, ResidueRow.value_addScaled, reading, ResidueRow.invisiblePair_value]
  norm_num [start, step]
  ring

/-- On this known family, a single reading at address ten identifies any rational setting. -/
theorem recover_amount (amount : ℚ) : (8/105 - (adjusted amount).value 10)/10 = amount := by
  rw [tenth_reading]
  ring

private def shift (k : ℕ) : ℚ :=
  step k + (((k%11 : ℕ) : ℚ) - ((k%10 : ℕ) : ℚ)) / 20

private theorem reading_adjusted (k : ℕ) : (adjusted (-1/20)).value k = start k + shift k := by
  rw [adjusted, ResidueRow.value_addScaled, reading, ResidueRow.invisiblePair_value]
  dsimp [shift]
  ring

private def gain (k : ℕ) : ℚ := 2*(1-start k)*shift k - (shift k)^2

private theorem gain_eq (k : ℕ) :
    gain k = (1-(row 0).value k)^2 - (1-(adjusted (-1/20)).value k)^2 := by
  rw [reading, reading_adjusted]
  unfold gain
  ring

private theorem residue_bounds (k n : ℕ) (hn : 0 < n) :
    (0 : ℚ) ≤ (k%n : ℕ) ∧ ((k%n : ℕ) : ℚ) ≤ (n : ℚ) - 1 := by
  have h : ((k%n : ℕ) : ℚ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt (Nat.mod_lt k hn)
  exact ⟨by positivity, by linarith⟩

private theorem gain_lower (k : ℕ) : -3 ≤ gain k := by
  obtain ⟨l₂,u₂⟩ := residue_bounds k 2 (by decide)
  obtain ⟨l₃,u₃⟩ := residue_bounds k 3 (by decide)
  obtain ⟨l₅,u₅⟩ := residue_bounds k 5 (by decide)
  obtain ⟨l₆,u₆⟩ := residue_bounds k 6 (by decide)
  obtain ⟨l₇,u₇⟩ := residue_bounds k 7 (by decide)
  obtain ⟨l₈,u₈⟩ := residue_bounds k 8 (by decide)
  obtain ⟨l₁₀,u₁₀⟩ := residue_bounds k 10 (by decide)
  obtain ⟨l₁₁,u₁₁⟩ := residue_bounds k 11 (by decide)
  norm_num only [Nat.cast_ofNat] at u₂ u₃ u₅ u₆ u₇ u₈ u₁₀ u₁₁
  have err : |1-start k| ≤ 2 := by
    rw [abs_le]; unfold start; constructor <;> linarith
  have move : |shift k| ≤ 3/5 := by
    rw [abs_le]; unfold shift step; constructor <;> linarith
  have prod := (abs_le.mp ((abs_mul _ _).trans_le (mul_le_mul err move (abs_nonneg _) (by norm_num)))).1
  have square := pow_le_pow_left₀ (abs_nonneg _) move 2
  rw [sq_abs] at square
  unfold gain
  nlinarith only [prod, square]

/-- Seven exact readings, with total squared error strictly more than one
thousandth below the original six-cut row. -/
theorem fits_and_saves :
    (adjusted (-1/20)).FitsThrough 7 ∧ (adjusted (-1/20)).energy + 1/1000 < (row 0).energy := by
  refine ⟨fits_seven _, ?_⟩
  have bound := ResidueRow.energy_gain_lower (row 0) (adjusted (-1/20)) gain gain_eq 3 gain_lower
    10000000 768 (by decide)
  have count : ResidueRow.gainUnits gain 10000000 768 = 50744 := by decide +kernel
  rw [count] at bound
  norm_num at bound ⊢
  linarith only [bound]

/-- Reversing the same adjustment also keeps seven readings exact, but increases
the complete error. The midpoint test uses the first certificate a second time. -/
theorem opposite_costs : (row 0).energy + 1/1000 < (adjusted (1/20)).energy := by
  have mid := ResidueRow.energy_midpoint_le (row 1) (adjusted (-1/20)) (adjusted (1/20))
    (fun k ↦ by simp only [adjusted, ResidueRow.value_addScaled]; ring)
  linarith only [mid, seventh_repair_raises_energy.2.2.2, fits_and_saves.2]

/-- A receiver given only addresses 1 through 9 cannot decide, on every member
of this family, whether the complete error improved over the original six-cut row. -/
theorem no_nine_reading_test :
    ¬ ∃ test : (Fin 9 → ℚ) → Prop, ∀ amount : ℚ,
      test (fun i ↦ (adjusted amount).value (i.val+1)) ↔
        (adjusted amount).energy < (row 0).energy := by
  rintro ⟨test, correct⟩
  have same : (fun i : Fin 9 ↦ (adjusted (-1/20)).value (i.val+1)) =
      (fun i : Fin 9 ↦ (adjusted (1/20)).value (i.val+1)) := by
    funext i
    exact (preserved _ (by omega : i.val+1 ≤ 9)).trans (preserved _ (by omega)).symm
  have saves := (correct (-1/20)).2 (by linarith only [fits_and_saves.2])
  rw [same] at saves
  linarith only [(correct (1/20)).1 saves, opposite_costs]

end SeventhTail

end CleanPeaches

#print axioms CleanPeaches.seventh_repair_raises_energy
#print axioms CleanPeaches.ResidueRow.repair_next
#print axioms CleanPeaches.exact_prefix_iff_approximation
#print axioms CleanPeaches.finite_windows_of_approximation
#print axioms CleanPeaches.finite_windows_iff_rh_of_density
#print axioms CleanPeaches.SeventhTail.fits_and_saves
#print axioms CleanPeaches.SeventhTail.opposite_costs
#print axioms CleanPeaches.SeventhTail.no_nine_reading_test
#print axioms CleanPeaches.SeventhTail.recover_amount
