import CleanPeaches.FiniteWindow
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-! A downstream client of the independent core. The divisor count and balanced-row
construction below specialize Pang and Hearthline's DivisorRows and BalancedPrefix.
The last fitted reading pays for the correcting label at every subsequent address. -/

noncomputable section
namespace CleanPeaches.FirstPower
open Finset
open scoped ArithmeticFunction.Moebius

private def divisorSum (f : ℕ → ℤ) (n : ℕ) := ∑ d ∈ n.divisors, f d

private theorem sum_divisorSum_eq_sum_floor (f : ℕ → ℤ) (N : ℕ) :
    (∑ k ∈ Ioc 0 N, divisorSum f k) = ∑ d ∈ Ioc 0 N, (N / d) • f d := by
  have divisors_eq (k : ℕ) (hk : k ∈ Ioc 0 N) :
      k.divisors = (Ioc 0 N).filter (· ∣ k) := by
    obtain ⟨hkpos, hkle⟩ := mem_Ioc.mp hk
    ext d
    rw [Nat.mem_divisors, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨hdk, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdk hkpos, (Nat.le_of_dvd hkpos hdk).trans hkle⟩, hdk⟩
    · exact fun h ↦ ⟨h.2, hkpos.ne'⟩
  calc
    _ = ∑ k ∈ Ioc 0 N, ∑ d ∈ Ioc 0 N, if d ∣ k then f d else 0 := by
      refine sum_congr rfl fun k hk ↦ ?_
      rw [divisorSum, divisors_eq k hk, sum_filter]
    _ = ∑ d ∈ Ioc 0 N, ∑ k ∈ Ioc 0 N, if d ∣ k then f d else 0 := sum_comm
    _ = _ := by
      refine sum_congr rfl fun d _ ↦ ?_
      rw [← sum_filter, sum_const, Nat.Ioc_filter_dvd_card_eq_div]

/-- The sum of the Möbius weights over all divisors is supported at one. -/
private theorem divisorSum_moebius (n : ℕ) :
    divisorSum (fun d ↦ μ d) n = if n = 1 then (1 : ℤ) else 0 := by
  change (∑ d ∈ n.divisors, μ d) = _
  rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
    ArithmeticFunction.one_apply]

/-- The floor-weighted Möbius sum is one for every positive cutoff and zero at cutoff zero. -/
private theorem sum_moebius_mul_floor (N : ℕ) :
    (∑ d ∈ Ioc 0 N, μ d * ((N / d : ℕ) : ℤ)) = if N = 0 then 0 else 1 := by
  calc
    _ = ∑ d ∈ Ioc 0 N, (N / d) • μ d := by
      exact sum_congr rfl fun d _ ↦ by simp [mul_comm]
    _ = ∑ k ∈ Ioc 0 N, divisorSum (fun d ↦ μ d) k :=
      (sum_divisorSum_eq_sum_floor (fun d ↦ μ d) N).symm
    _ = _ := by cases N <;> simp [divisorSum_moebius]

/-- For `1 ≤ k ≤ N` the row with labels `1, …, N` reads one. Labels above `k` have zero
floor multiplier. This is the integer prefix used by the residue sensors. -/
private theorem sum_moebius_mul_floor_of_pos_le {k N : ℕ} (hk : 0 < k) (hkN : k ≤ N) :
    (∑ d ∈ Icc 1 N, μ d * ((k / d : ℕ) : ℤ)) = 1 := by
  calc
    _ = ∑ d ∈ Ioc 0 k, μ d * ((k / d : ℕ) : ℤ) := by
      symm
      apply sum_subset
      · intro d hd
        exact mem_Icc.mpr ⟨(mem_Ioc.mp hd).1, (mem_Ioc.mp hd).2.trans hkN⟩
      · intro d hd hdk
        have hlt : k < d :=
          lt_of_not_ge fun h ↦ hdk (mem_Ioc.mpr ⟨(mem_Icc.mp hd).1, h⟩)
        simp [Nat.div_eq_of_lt hlt]
    _ = 1 := by simpa [hk.ne'] using sum_moebius_mul_floor k

/-- The same prefix after mapping the integer weights into a coefficient ring. -/
private theorem cast_sum_moebius_mul_floor_of_pos_le (R : Type*) [Ring R]
    {k N : ℕ} (hk : 0 < k) (hkN : k ≤ N) :
    (∑ d ∈ Icc 1 N, (μ d : R) * ((k / d : ℕ) : R)) = 1 := by
  simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_one] using
    congrArg (fun z : ℤ ↦ (z : R)) (sum_moebius_mul_floor_of_pos_le hk hkN)


/-- The slope of the first N Möbius weights before introducing the final label. -/
def moebiusSlope (N : ℕ) : ℚ := ∑ d ∈ Icc 1 N, (μ d : ℚ) / d

def balancedPrefix (N : ℕ) : ResidueRow where
  support := Icc 1 (N + 1)
  positive _ h := (mem_Icc.mp h).1
  weight d := if d.val = N + 1 then ((N + 1 : ℕ) : ℚ) * moebiusSlope N else -(μ d.val : ℚ)

/-- Evaluating the balanced row separates the old Möbius terms from its one correcting label. -/
theorem balancedPrefix_rowSum (N : ℕ) (f : ℕ → ℚ) :
    rowSum (balancedPrefix N).weight (fun d ↦ f d.val) =
      -(∑ d ∈ Icc 1 N, (μ d : ℚ) * f d) + ((N + 1 : ℕ) : ℚ) * moebiusSlope N * f (N + 1) := by
  let term (d : ℕ) : ℚ :=
    (if d = N + 1 then ((N + 1 : ℕ) : ℚ) * moebiusSlope N else -(μ d : ℚ)) * f d
  change (∑ d : ↥(Icc 1 (N + 1)), term d.val) = _
  rw [sum_coe_sort, sum_Icc_succ_top (Nat.succ_pos N)]
  simp only [term]
  congr 1
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro d hd
  have h : d ≠ N + 1 := by have := (mem_Icc.mp hd).2; omega
  simp [h]


private def frac (k d : ℕ) : ℚ := ((k % d : ℕ) : ℚ) / d

private def marked (N k : ℕ) : ℚ := ∑ d ∈ Icc 1 N, (μ d : ℚ) * frac k d

private theorem reading (N k : ℕ) :
    (balancedPrefix N).value k = -marked N k + (k % (N+1) : ℕ) * moebiusSlope N := by
  rw [ResidueRow.value, balancedPrefix_rowSum N (fun d ↦ ((k % d : ℕ) : ℚ) / d)]
  unfold marked frac
  congr 1
  have hq : ((N+1 : ℕ) : ℚ) ≠ 0 := by positivity
  field_simp

/-- On integer cells this is the negative of Báez-Duarte's B_(H+1), eq. (1.14)
in arXiv:math/0011254v1. The extra Möbius term cancels its own slope correction. -/
theorem baezDuarte_reading (H k : ℕ) :
    (balancedPrefix H).value k =
      -((∑ d ∈ Icc 1 (H+1), (μ d : ℚ) * (((k % d : ℕ) : ℚ) / d)) -
        ((k % (H+1) : ℕ) : ℚ) * moebiusSlope (H+1)) := by
  rw [reading]
  unfold marked frac moebiusSlope
  simp only [sum_Icc_succ_top (Nat.succ_pos H)]
  ring

theorem fits (N : ℕ) : (balancedPrefix N).FitsThrough N := by
  intro k hk hle
  rw [reading, Nat.mod_eq_of_lt (by omega : k < N+1)]
  rw [← cast_sum_moebius_mul_floor_of_pos_le ℚ hk hle]
  unfold marked moebiusSlope
  rw [mul_sum, ← sum_neg_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  have hp : 0 < d := (mem_Icc.mp hd).1
  have hq : (d : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have h : ((k % d : ℕ) : ℚ) + (d : ℚ) * (k / d : ℕ) = k := by
    exact_mod_cast Nat.mod_add_div k d
  dsimp [frac]
  field_simp
  linarith only [congrArg (fun x : ℚ ↦ (μ d : ℚ) * x) h]

private theorem frac_bounds (k : ℕ) {d : ℕ} (hd : 0 < d) :
    0 ≤ frac k d ∧ frac k d ≤ 1 := by
  unfold frac
  exact ⟨by positivity, (div_le_one (by exact_mod_cast hd)).mpr (by exact_mod_cast (Nat.mod_lt k hd).le)⟩

/-- At positive cutoff H the error is at most H even at addresses beyond the exact fit. -/
theorem error_le {H : ℕ} (hH : 0 < H) (k : ℕ) : |1 - (balancedPrefix H).value k| ≤ (H : ℚ) := by
  let t : ℚ := (k % (H + 1) : ℕ) / (H : ℚ)
  have hp : (0 : ℚ) < H := by exact_mod_cast hH
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := (div_le_one hp).2 (by exact_mod_cast Nat.le_of_lt_succ (Nat.mod_lt k (Nat.succ_pos H)))
  have recover : t * (H : ℚ) = (k % (H+1) : ℕ) := div_mul_cancel₀ _ hp.ne'
  have fixed := fits H H hH le_rfl
  rw [reading, Nat.mod_eq_of_lt (Nat.lt_succ_self H)] at fixed
  have last : (H : ℚ) * moebiusSlope H = 1 + marked H H := by linarith
  let term (d : ℕ) := (μ d : ℚ) * (frac k d - t * frac H d)
  have ident : 1 - (balancedPrefix H).value k = 1-t + ∑ d ∈ Icc 1 H, term d := by
    rw [reading, ← recover, mul_assoc, last]
    simp only [term, marked, mul_sub, sum_sub_distrib]
    ring_nf
    simp [mul_sum, mul_comm, mul_left_comm]
  have hone : term 1 = 0 := by simp [term,frac,Nat.mod_one]
  have hcap (d : ℕ) (hd : d ∈ (Icc 1 H).erase 1) : |term d| ≤ 1 := by
    have pos := (mem_Icc.mp (mem_of_mem_erase hd)).1
    have a := frac_bounds k pos
    have b := frac_bounds H pos
    have tb : t * frac H d ≤ 1 := (mul_le_mul ht1 b.2 b.1 zero_le_one).trans_eq (one_mul 1)
    have diff : |frac k d - t * frac H d| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith [mul_nonneg ht b.1]⟩
    have mu : |(μ d : ℚ)| ≤ 1 := by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
    rw [show |term d| = |(μ d : ℚ)| * |frac k d - t * frac H d| by simp [term]]
    exact (mul_le_mul mu diff (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have mem : 1 ∈ Icc 1 H := mem_Icc.mpr ⟨le_rfl,hH⟩
  have erase := sum_erase_add (s := Icc 1 H) term mem
  rw [hone,add_zero] at erase
  rw [ident, ← erase]
  calc
    _ ≤ |1-t| + ∑ d ∈ (Icc 1 H).erase 1, |term d| :=
      (abs_add_le _ _).trans (add_le_add_right (abs_sum_le_sum_abs _ _) _)
    _ ≤ 1 + ∑ _d ∈ (Icc 1 H).erase 1, (1 : ℚ) :=
      add_le_add (by rw [abs_of_nonneg (sub_nonneg.mpr ht1)]; linarith) (sum_le_sum hcap)
    _ = _ := by
      simp only [sum_const, nsmul_eq_mul, mul_one, card_erase_of_mem mem, Nat.card_Icc]
      norm_cast
      omega

open MeasureTheory Filter
open scoped Topology

/-- The L¹ error on the same unit interval used for the row's squared L² error. -/
def meanAbsError (H : ℕ) : ℝ :=
  ∫ x, ‖(cellConstant - (balancedPrefix H).vector) x‖ ∂cellMeasure

theorem energy_div_le_meanAbs {H : ℕ} (hH : 0 < H) :
    (balancedPrefix H).energy / (H:ℝ) ≤ meanAbsError H := by
  have : IsFiniteMeasure cellMeasure := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioc])
  let r := balancedPrefix H
  let f := cellConstant - r.vector
  have hi : Integrable (fun x : ℝ ↦ ‖f x‖) cellMeasure :=
    ((Lp.memLp f).integrable (by norm_num)).norm
  have pos : (0:ℝ) < H := by exact_mod_cast hH
  apply (div_le_iff₀ pos).2
  change ‖f‖^2 ≤ (∫ x, ‖f x‖ ∂cellMeasure) * H
  rw [norm_sq_cells,mul_comm,← integral_const_mul]
  apply integral_mono_of_nonneg (ae_of_all _ fun x ↦ sq_nonneg _) (hi.const_mul _)
  filter_upwards [r.residual_ae] with x hx
  have h : ‖f x‖ ≤ (H:ℝ) := by
    change ‖(cellConstant - r.vector) x‖ ≤ _
    rw [hx, show (1:ℂ) - (r.value ⌊x⁻¹⌋₊ : ℂ) = ((1-r.value ⌊x⁻¹⌋₊ : ℚ) : ℂ) by simp,
      Complex.norm_ratCast]
    exact_mod_cast error_le hH ⌊x⁻¹⌋₊
  exact (sq _).trans_le (mul_le_mul_of_nonneg_right h (norm_nonneg _))

/-- Eq. (1.16) of Báez-Duarte supplies the L¹ input on paper. The Lean conclusion
retains this input and measures energy relative to the growing cutoff. -/
theorem sublinear_of_meanAbs (mean : Tendsto meanAbsError atTop (𝓝 0)) :
    Tendsto (fun H : ℕ ↦ (balancedPrefix H).energy / (H:ℝ)) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ mean
  · exact Eventually.of_forall fun H ↦ div_nonneg (sq_nonneg _) (Nat.cast_nonneg H)
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with H hH
    exact energy_div_le_meanAbs hH

/-- Sublinear energy recovers the classical boundary Re(s)=1 through the row's
Mellin obstruction. At the pole the bound does not apply. -/
theorem nonvanishing_on_one_of_meanAbs (mean : Tendsto meanAbsError atTop (𝓝 0))
    {s : ℂ} (line : s.re = 1) (hpole : s ≠ 1) : riemannZeta s ≠ 0 := by
  intro hz
  have hs0 : s ≠ 0 := Complex.ne_zero_of_re_pos (by linarith)
  let c := ‖1/s‖^2
  have hc : 0 < c := sq_pos_of_pos (norm_pos_iff.mpr (one_div_ne_zero hs0))
  obtain ⟨K,small⟩ := eventually_atTop.mp ((sublinear_of_meanAbs mean).eventually_lt_const hc)
  let H := max K 1
  have pos : (0:ℝ) < H := by
    exact_mod_cast (show 0 < H from le_max_right K 1)
  have low := (balancedPrefix H).energy_lower_bound (fits H) (by linarith : 1/2 < s.re) hpole hz
  rw [line, show (2:ℝ)*1-1=1 by norm_num, one_mul, Real.rpow_one] at low
  have high := (div_lt_iff₀ pos).mp (small H (le_max_left _ _))
  change c * ((H:ℝ)+1) ≤ _ at low
  linarith

/-- The explicit row pays at most H²/(H+1) over the entire infinite tail. -/
theorem energy_le {H : ℕ} (hH : 0 < H) :
    (balancedPrefix H).energy ≤ (H:ℝ)^2/(H+1) := by
  let r := balancedPrefix H
  have lower (i : ℕ) : -((H:ℝ)^2 / (((i:ℝ)+1)*(i+2))) ≤ -(r.cellCharge i : ℝ) := by
    apply neg_le_neg
    have sq := pow_le_pow_left₀ (abs_nonneg _) (error_le hH (i+1)) 2
    rw [sq_abs] at sq
    have capQ : r.cellCharge i ≤ (H:ℚ)^2 / (((i:ℚ)+1)*(i+2)) :=
      div_le_div_of_nonneg_right sq (by positivity)
    simpa only [Rat.cast_div,Rat.cast_pow,Rat.cast_natCast,Rat.cast_add,Rat.cast_one,Rat.cast_ofNat,Rat.cast_mul] using (Rat.cast_le (K := ℝ)).mpr capQ
  have tail := tail_lower r.hasSum_cellCharges.neg lower H
  have early : ∑ i ∈ range H, -(r.cellCharge i : ℝ) = 0 := by
    apply sum_eq_zero
    intro i hi
    have ok := fits H (i+1) (Nat.succ_pos i) (mem_range.mp hi)
    simp [r,ResidueRow.cellCharge,ok]
  rw [early, zero_sub, neg_le_neg_iff] at tail
  exact tail

/-- The finite bill inherits the same bound at the actual, coefficient-dependent horizon. -/
theorem bill_le {H : ℕ} (hH : 0 < H) :
    (balancedPrefix H).bill H ≤ (H:ℚ)^2/(H+1) := by
  have price := ((balancedPrefix H).bill_encloses H).1.trans (energy_le hH)
  apply (Rat.cast_le (K := ℝ)).mp
  simpa only [Rat.cast_div,Rat.cast_pow,Rat.cast_natCast,Rat.cast_add,Rat.cast_one] using price

/-- For every requested cutoff the power-one clause has an explicit witness. -/
theorem all_cutoffs (K : ℕ) : ∃ (H : ℕ) (r : ResidueRow),
    K ≤ H ∧ r.FitsThrough H ∧ (r.bill H)^1 ≤ (H:ℚ)+1 := by
  let H := max K 1
  have pos : 0 < H := le_max_right K 1
  refine ⟨H,balancedPrefix H,le_max_left _ _,fits H,?_⟩
  rw [pow_one]
  apply (bill_le pos).trans
  apply (div_le_iff₀ (by positivity)).2
  nlinarith [Nat.cast_nonneg (α:=ℚ) H]

/-- A late square-budget witness for every starting cutoff would already exclude
every zero strictly to the right of three quarters (apart from the pole). -/
theorem nonvanishing_of_square_budget
    (squares : ∀ K : ℕ, ∃ (H : ℕ) (r : ResidueRow), K ≤ H ∧ r.FitsThrough H ∧
      (r.bill H)^2 ≤ (H:ℚ)+1) {s : ℂ} (hs : 3/4 < s.re) (hpole : s ≠ 1) :
    riemannZeta s ≠ 0 := by
  apply zeta_ne_zero_of_row_power (β := 1/2) ?_ (by linarith) (by linarith) hpole
  refine ⟨2, fun K ↦ ?_⟩
  obtain ⟨H,r,large,fit,paid⟩ := squares K
  let x : ℝ := (H:ℝ)+1
  have x1 : 1 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg H)
  have b : (r.bill H : ℝ)^2 ≤ x := by
    simpa [x] using (Rat.cast_le (K:=ℝ)).mpr paid
  have root : (r.bill H:ℝ) ≤ Real.sqrt x := by
    nlinarith only [b, Real.sq_sqrt (zero_le_one.trans x1), Real.sqrt_nonneg x]
  have ge : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt x1
  refine ⟨H,r,large,fit,(r.bill_encloses H).2.trans ?_⟩
  change (r.bill H:ℝ)+1 ≤ 2 * x^(1/(2:ℝ))
  rw [← Real.sqrt_eq_rpow]
  linarith

end CleanPeaches.FirstPower

#print axioms CleanPeaches.FirstPower.baezDuarte_reading
#print axioms CleanPeaches.FirstPower.nonvanishing_on_one_of_meanAbs
#print axioms CleanPeaches.FirstPower.sublinear_of_meanAbs
#print axioms CleanPeaches.FirstPower.energy_le
#print axioms CleanPeaches.FirstPower.all_cutoffs
#print axioms CleanPeaches.FirstPower.nonvanishing_of_square_budget
