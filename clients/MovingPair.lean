import clients.FirstPower
import clients.PrefixRepair

/-! A uniform two-label rule for the finite square bill. At cutoff H the first
new label is H+3. A half-unit change there matches the two settings at cutoff seven. -/
noncomputable section
namespace CleanPeaches.MovingPair
open Finset ResidueRow

/-- The weight at 1 is immaterial to every reading but counts toward the billing window.
Use the zero weight there, as in the six-cut worksheet. -/
def base (H : ℕ) : ResidueRow :=
  { FirstPower.balancedPrefix H with
    weight := fun d ↦ if d.val = 1 then 0 else (FirstPower.balancedPrefix H).weight d }

theorem base_value (H k : ℕ) : (base H).value k = (FirstPower.balancedPrefix H).value k := by
  unfold ResidueRow.value rowSum
  apply sum_congr rfl
  intro d _
  by_cases h : d.val = 1 <;> simp [base, h, Nat.mod_one]

def pair (H : ℕ) := invisiblePair (H+2)
def halfStep (H : ℕ) : ℚ := 1 / (2 * ((H : ℚ)+3))
def row (H : ℕ) (amount : ℚ) := (base H).addScaled (pair H) amount

theorem reading (H : ℕ) (amount : ℚ) (k : ℕ) :
    (row H amount).value k = (base H).value k + amount * (pair H).value k :=
  value_addScaled ..

theorem preserved {H k : ℕ} (hk : k ≤ H+2) (amount : ℚ) :
    (row H amount).value k = (base H).value k := by
  simp [reading, pair, invisiblePair_on_prefix hk]

theorem fits (H : ℕ) (amount : ℚ) : (row H amount).FitsThrough H := by
  intro k hk bound
  rw [preserved (by omega : k ≤ H+2), base_value]
  exact FirstPower.fits H k hk bound

/-- At seven the scale and both complete rows of readings specialize to the
previous worked example. Padding the support adds only zero weights. -/
theorem at_seven (amount : ℚ) (k : ℕ) :
    (row 7 amount).value k = (SeventhTail.adjusted amount).value k := by
  have weights : ∀ d : Fin 9, (base 7).coeff d.val = (SixthCut.row 1).coeff d.val := by decide +kernel
  have same : (base 7).value k = (SixthCut.row 1).value k := by
    rw [value_eq_sum_over (base 7) k (s := Icc 1 8) (by rfl),
      value_eq_sum_over (SixthCut.row 1) k (s := Icc 1 8) (by decide +kernel)]
    apply sum_congr rfl
    intro d hd
    have le := (mem_Icc.mp hd).2
    rw [weights ⟨d, by omega⟩]
  simp only [reading, same, SeventhTail.adjusted, value_addScaled, pair]

theorem recover (H : ℕ) (amount : ℚ) :
    ((base H).value (H+3) - (row H amount).value (H+3)) / ((H : ℚ)+3) = amount := by
  rw [reading]
  have p : (pair H).value (H+3) = -((H : ℚ)+3) := by
    change (invisiblePair (H+2)).value ((H+2)+1) = _
    rw [invisiblePair_at_next]
    push_cast
    ring
  rw [p]
  field_simp
  ring

private theorem amplitude_mono (H : ℕ) {a b : ℚ} (h : |a| ≤ |b|) :
    (row H a).amplitude ≤ (row H b).amplitude := by
  unfold amplitude
  apply add_le_add_right
  apply sum_le_sum
  intro d _
  change |(base H).coeff d.val + a*(pair H).coeff d.val| ≤
    |(base H).coeff d.val + b*(pair H).coeff d.val|
  by_cases hb : d.val ∈ (base H).support
  · have le : d.val ≤ H+1 := (mem_Icc.mp hb).2
    have hp : d.val ∉ (pair H).support := by
      change d.val ∉ ({H+3, H+4} : Finset ℕ)
      simp only [mem_insert, mem_singleton]; omega
    simp [coeff, hp]
  · have zero : (base H).coeff d.val = 0 := by simp [coeff, hb]
    simp only [zero, zero_add, abs_mul]
    exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

theorem window_mono (H : ℕ) {a b : ℚ} (h : |a| ≤ |b|) :
    (row H a).window H ≤ (row H b).window H := by
  have ha : 0 ≤ (row H a).amplitude := by unfold amplitude; positivity
  exact max_le_max_left H (Nat.ceil_mono (pow_le_pow_left₀ ha (amplitude_mono H h) 2))

theorem base_window_le (H : ℕ) (a : ℚ) : (base H).window H ≤ (row H a).window H := by
  let r := base H
  let p := pair H
  let f (d : ℕ) := |r.coeff d|
  have zero : (row H 0).amplitude = r.amplitude := by
    change 1 + (∑ d : ↥(r.support ∪ p.support), |r.coeff d.val + 0*p.coeff d.val|) =
      1 + ∑ d : ↥r.support, |r.weight d|
    simp only [zero_mul, add_zero]
    congr 1
    calc
      (∑ d : ↥(r.support ∪ p.support), f d.val) = ∑ d ∈ r.support ∪ p.support, f d :=
        sum_coe_sort ..
      _ = ∑ d ∈ r.support, f d := (sum_subset subset_union_left
        (fun d _ hd ↦ by simp [f, coeff, hd])).symm
      _ = ∑ d : ↥r.support, |r.weight d| := by
        rw [← sum_coe_sort]
        apply sum_congr rfl
        intro d _
        simp [f, coeff, d.property]
  have eq : (row H 0).window H = r.window H := by simp only [window, zero]
  exact eq ▸ window_mono H (a := 0) (b := a) (by simp)

theorem same_window (H : ℕ) (a : ℚ) : (row H (-a)).window H = (row H a).window H := by
  apply le_antisymm <;> apply window_mono <;> simp

/-- One signed sum, in the same window that the actual positive and negative
settings will each be billed for. -/
def cross (H W : ℕ) : ℚ := ∑ i ∈ range W,
  (1 - (base H).value (i+1)) * (pair H).value (i+1) / (((i : ℚ)+1)*(i+2))

def curvature (H W : ℕ) : ℚ := ∑ i ∈ range W,
  ((pair H).value (i+1))^2 / (((i : ℚ)+1)*(i+2))

/-- Grid-independent quadratic on any fixed billing window. -/
theorem window_difference (H W : ℕ) (a : ℚ) :
    (∑ i ∈ range W, (row H a).cellCharge i) - (∑ i ∈ range W, (base H).cellCharge i) =
      a^2 * curvature H W - 2*a * cross H W := by
  unfold curvature cross
  rw [← sum_sub_distrib, mul_sum, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [cellCharge, reading]
  ring

/-- Even an unrestricted rational turn can save at most C²/D over the
original bill when the curvature D is positive. The enlarged window can
only add nonnegative charges. The division-free inequality also covers D=0. -/
theorem any_amount_saving (H : ℕ) (a : ℚ) :
    curvature H ((base H).window H) * ((base H).bill H - (row H a).bill H) ≤
      (cross H ((base H).window H))^2 := by
  let W := (base H).window H
  let C := cross H W
  let D := curvature H W
  have hd : 0 ≤ D := sum_nonneg fun i _ ↦ by positivity
  have covered : ∑ i ∈ range W, (row H a).cellCharge i ≤ (row H a).bill H :=
    sum_le_sum_of_subset_of_nonneg (range_mono (base_window_le H a))
      (fun i _ _ ↦ by unfold cellCharge; positivity)
  have quad := window_difference H W a
  have gap : (base H).bill H - (row H a).bill H ≤ 2*a*C - a^2*D := by
    change (∑ i ∈ range W, (base H).cellCharge i) - (row H a).bill H ≤ _
    linarith only [covered,quad]
  change D * ((base H).bill H - (row H a).bill H) ≤ C^2
  nlinarith only [mul_le_mul_of_nonneg_left gap hd, sq_nonneg (a*D-C)]

/-- A smaller rational turn is a strict saving if the original window still
applies and the quadratic charge is less than the signed saving. -/
theorem smaller_turn_iff (H : ℕ) (a : ℚ)
    (window_ok : (row H a).window H = (base H).window H) :
    (row H a).bill H < (base H).bill H ↔
      a^2 * curvature H ((base H).window H) < 2*a * cross H ((base H).window H) := by
  have t := window_difference H ((base H).window H) a
  unfold bill
  rw [window_ok]
  constructor <;> intro h <;> linarith only [h,t]

/-- If a positive radius fits inside the old billing window and the signed
correlation there is nonzero, some nonzero rational turn strictly reduces the
actual finite bill. This holds at every cutoff satisfying those two tests. -/
theorem exists_smaller_turn (H : ℕ) {radius : ℚ} (hr : 0 < radius)
    (room : (row H radius).window H ≤ (base H).window H)
    (signal : cross H ((base H).window H) ≠ 0) :
    ∃ a : ℚ, 0 < |a| ∧ |a| ≤ radius ∧ (row H a).bill H < (base H).bill H := by
  let W := (base H).window H
  let C := cross H W
  let D := curvature H W
  have hd : 0 ≤ D := Finset.sum_nonneg fun i _ ↦ by positivity
  have hc : 0 < |C| := abs_pos.mpr signal
  let u := min radius (|C|/(D+1))
  have hu : 0 < u := lt_min hr (div_pos hc (by positivity))
  have ur : u ≤ radius := min_le_left ..
  have ud : u*(D+1) ≤ |C| := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  let a := if 0 ≤ C then u else -u
  have size : |a| = u := by dsimp only [a]; split <;> simp [abs_of_pos hu]
  have aligned : a*C = u*|C| := by
    dsimp only [a]; split <;> rename_i h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  have a2 : a^2 = u^2 := by rw [← size, sq_abs]
  have descent : a^2*D < 2*a*C := by
    rw [a2, mul_assoc, aligned]
    nlinarith only [mul_le_mul_of_nonneg_left ud hu.le, mul_pos hu hc, sq_pos_of_pos hu]
  have covered : (row H a).window H ≤ W :=
    (window_mono H (a := a) (b := radius) (by simpa only [size, abs_of_pos hr] using ur)).trans room
  have paid : (row H a).bill H ≤ ∑ i ∈ range W, (row H a).cellCharge i :=
    sum_le_sum_of_subset_of_nonneg (range_mono covered) (fun i _ _ ↦ by unfold cellCharge; positivity)
  have quad := window_difference H W a
  refine ⟨a, size.symm ▸ hu, size.trans_le ur, paid.trans_lt ?_⟩
  change _ < ∑ i ∈ range W, (base H).cellCharge i
  linarith only [quad, descent]

theorem bill_difference (H : ℕ) (a : ℚ) :
    (row H (-a)).bill H - (row H a).bill H = 4*a * cross H ((row H a).window H) := by
  unfold bill cross
  rw [same_window, ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [cellCharge, reading]
  ring

def choice (H : ℕ) : ℚ :=
  let a := halfStep H
  if 0 ≤ cross H ((row H a).window H) then a else -a

theorem cheapest (H : ℕ) :
    (row H (choice H)).bill H =
      min ((row H (halfStep H)).bill H) ((row H (-(halfStep H))).bill H) := by
  have diff := bill_difference H (halfStep H)
  have pos : 0 < 4*halfStep H := by unfold halfStep; positivity
  by_cases h : 0 ≤ cross H ((row H (halfStep H)).window H)
  · simp only [choice, ite_eq_left h]
    exact (min_eq_left (by linarith only [diff, mul_nonneg pos.le h])).symm
  · simp only [choice, ite_eq_right h]
    exact (min_eq_right (by linarith only [diff, mul_nonpos_of_nonneg_of_nonpos pos.le (le_of_not_ge h)])).symm

theorem square_iff (H : ℕ) :
    ((row H (choice H)).bill H)^2 ≤ (H : ℚ)+1 ↔
      ((row H (halfStep H)).bill H)^2 ≤ (H : ℚ)+1 ∨
      ((row H (-(halfStep H))).bill H)^2 ≤ (H : ℚ)+1 := by
  rw [cheapest]
  rcases le_total ((row H (halfStep H)).bill H) ((row H (-(halfStep H))).bill H) with h | h
  · rw [min_eq_left h]
    exact ⟨Or.inl, fun t ↦ t.elim id ((pow_le_pow_left₀ (bill_nonneg ..) h 2).trans ·)⟩
  · rw [min_eq_right h]
    exact ⟨Or.inr, fun t ↦ t.elim ((pow_le_pow_left₀ (bill_nonneg ..) h 2).trans ·) id⟩

/-- The exact weighted floor count used by the integer sweep. -/
theorem floor_reading (H k : ℕ) :
    (base H).value k =
      (∑ d ∈ Icc 1 H, (ArithmeticFunction.moebius d : ℚ) * ((k/d : ℕ) : ℚ)) -
      ((H+1 : ℕ) : ℚ) * FirstPower.moebiusSlope H * ((k/(H+1) : ℕ) : ℚ) := by
  let f (d : ℕ) := ((k%d : ℕ) : ℚ) / d
  have splitFrac (d : ℕ) (hd : 0 < d) : f d = (k : ℚ)/d - (k/d : ℕ) := by
    have h : ((k%d : ℕ) : ℚ) + (d : ℚ) * (k/d : ℕ) = k := by exact_mod_cast Nat.mod_add_div k d
    dsimp [f]
    field_simp
    linarith only [h]
  have marked : (∑ d ∈ Icc 1 H, (ArithmeticFunction.moebius d : ℚ) * f d) =
      (k : ℚ)*FirstPower.moebiusSlope H -
        ∑ d ∈ Icc 1 H, (ArithmeticFunction.moebius d : ℚ) * ((k/d : ℕ) : ℚ) := by
    unfold FirstPower.moebiusSlope
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro d hd
    rw [splitFrac d (mem_Icc.mp hd).1]
    ring
  rw [base_value, ResidueRow.value, FirstPower.balancedPrefix_rowSum H f, marked,
    splitFrac (H+1) (Nat.succ_pos H)]
  push_cast
  field_simp
  ring

private theorem half_change {H : ℕ} {a : ℚ} (ha : |a| ≤ halfStep H) (k : ℕ) :
    |a*(pair H).value k| ≤ 1/2 := by
  have hp : |(pair H).value k| ≤ (H : ℚ)+3 := by
    apply (pair_abs_le (H+2) k).trans
    push_cast
    linarith
  calc
    _ = |a| * |(pair H).value k| := abs_mul ..
    _ ≤ halfStep H * ((H : ℚ)+3) := mul_le_mul ha hp (abs_nonneg _) (by unfold halfStep; positivity)
    _ = 1/2 := by unfold halfStep; field_simp

/-- Both signs have zero effect before H+3. Their common quadratic charge in
any window is bounded by a telescoping tail starting at that address. -/
private theorem bend_le (H W : ℕ) :
    (halfStep H)^2 * curvature H W ≤ 1/(4*((H : ℚ)+3)) := by
  let a := halfStep H
  let remaining (i : ℕ) : ℚ := 1/(4*((max (H+2) i : ℕ)+1 : ℚ))
  unfold curvature
  rw [mul_sum]
  have sumBound : ∑ i ∈ range W, a^2 * ((pair H).value (i+1)^2 / (((i : ℚ)+1)*(i+2))) ≤
      ∑ i ∈ range W, (remaining i - remaining (i+1)) := by
    apply sum_le_sum
    intro i _
    by_cases early : i < H+2
    · have invisible : (pair H).value (i+1) = 0 := invisiblePair_on_prefix early
      have eq : remaining i = remaining (i+1) := by
        dsimp only [remaining]
        rw [max_eq_left early.le, max_eq_left (show i+1 ≤ H+2 by omega)]
      rw [eq, sub_self, invisible]
      simp
    · have hi : H+2 ≤ i := Nat.le_of_not_gt early
      have tel : remaining i - remaining (i+1) = (1/2 : ℚ)^2 / (((i : ℚ)+1)*(i+2)) := by
        dsimp only [remaining]
        rw [max_eq_right hi, max_eq_right (show H+2 ≤ i+1 by omega)]
        push_cast
        field_simp
        ring
      rw [tel, ← mul_div_assoc, ← mul_pow]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have ha : |a| ≤ halfStep H := (abs_of_nonneg (by dsimp [a, halfStep]; positivity)).le
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (half_change ha (i+1)) 2
  rw [sum_range_sub'] at sumBound
  have start : remaining 0 = 1/(4*((H : ℚ)+3)) := by
    dsimp only [remaining]
    rw [max_eq_left (Nat.zero_le (H+2))]
    push_cast
    ring
  exact sumBound.trans (start ▸ sub_le_self _ (by dsimp [remaining]; positivity))

/-- Irrespective of the sign correlation, taking the cheaper of the full
turns adds at most 1/[4(H+3)] to the baseline's *whole* energy. -/
theorem cheapest_le_energy (H : ℕ) :
    ((row H (choice H)).bill H : ℝ) ≤ (base H).energy + 1/(4*((H : ℝ)+3)) := by
  let a := halfStep H
  let W := (row H a).window H
  let orig := ∑ i ∈ range W, (base H).cellCharge i
  have pos := window_difference H W a
  have neg := window_difference H W (-a)
  have avg : (row H (-a)).bill H + (row H a).bill H =
      2*orig + 2*(a^2*curvature H W) := by
    unfold bill
    rw [same_window]
    dsimp only [orig, W] at *
    linear_combination pos + neg
  have upper : (row H (choice H)).bill H ≤ orig + 1/(4*((H : ℚ)+3)) := by
    rw [cheapest]
    change min ((row H a).bill H) ((row H (-a)).bill H) ≤ _
    have cost : a^2*curvature H W ≤ 1/(4*((H : ℚ)+3)) := bend_le H W
    linarith only [min_le_left ((row H a).bill H) ((row H (-a)).bill H),
      min_le_right ((row H a).bill H) ((row H (-a)).bill H), avg, cost]
  have actual : (orig : ℝ) ≤ (base H).energy := by
    rw [← (base H).hasSum_cellCharges.tsum_eq]
    dsimp only [orig]
    push_cast
    apply (base H).hasSum_cellCharges.summable.sum_le_tsum
    intro i _
    unfold cellCharge
    positivity
  calc
    ((row H (choice H)).bill H : ℝ) ≤ (orig : ℝ) + 1/(4*((H : ℝ)+3)) := by
      simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_mul, Rat.cast_ofNat,
        Rat.cast_natCast] using (Rat.cast_le (K := ℝ)).2 upper
    _ ≤ _ := add_le_add_left actual _

private theorem energy_delta_from_prefix (r s : ResidueRow) (K : ℕ) (cap : ℚ)
    (same : ∀ k ≤ K, r.value k = s.value k)
    (bound : ∀ k, -cap ≤ (1-r.value k)^2 - (1-s.value k)^2) :
    -(cap : ℝ) / ((K : ℝ)+1) ≤ r.energy - s.energy := by
  let g (k : ℕ) := (1-r.value k)^2 - (1-s.value k)^2
  have counts : gainUnits g 1 K = 0 := by
    apply sum_eq_zero
    intro i hi
    simp [g, same (i+1) (mem_range.mp hi)]
  have t := energy_gain_lower r s g (fun _ ↦ rfl) cap bound 1 K (by decide)
  simpa [counts, neg_div] using t

/-- At any cutoff and either sign, even a variable move of size at most the
half-step changes the complete energy by less than one unit. -/
theorem energy_band {H : ℕ} (hH : 0 < H) {a : ℚ} (ha : |a| ≤ halfStep H) :
    |(row H a).energy - (base H).energy| ≤ ((H : ℝ)+1/4)/(H+3) := by
  let cap : ℚ := (H : ℚ)+1/4
  have sqdiff (k : ℕ) : |(1-(row H a).value k)^2 - (1-(base H).value k)^2| ≤ cap := by
    let e := 1 - (base H).value k
    let d := a * (pair H).value k
    have he : |e| ≤ (H : ℚ) := by simpa [e, base_value] using FirstPower.error_le hH k
    have hd : |d| ≤ 1/2 := half_change ha k
    have prod : |e*d| ≤ (H : ℚ)*(1/2) :=
      (abs_mul ..).trans_le (mul_le_mul he hd (abs_nonneg _) (by positivity))
    have sq := pow_le_pow_left₀ (abs_nonneg _) hd 2
    rw [sq_abs] at sq
    rw [reading, show 1-((base H).value k+a*(pair H).value k) = e-d by dsimp [e,d]; ring]
    change |(e-d)^2-e^2| ≤ (H : ℚ)+1/4
    rw [abs_le] at prod ⊢
    constructor <;> nlinarith only [prod.1, prod.2, sq, sq_nonneg d]
  have lo := energy_delta_from_prefix (row H a) (base H) (H+2) cap
    (fun _ hk ↦ preserved hk a) (fun k ↦ (abs_le.mp (sqdiff k)).1)
  have hi := energy_delta_from_prefix (base H) (row H a) (H+2) cap
    (fun _ hk ↦ (preserved hk a).symm) (fun k ↦ by linarith only [(abs_le.mp (sqdiff k)).2])
  simp only [cap, Rat.cast_add, Rat.cast_natCast, Rat.cast_div, Rat.cast_one,
    Rat.cast_ofNat, Nat.cast_add, Nat.cast_ofNat, neg_div] at lo hi
  rw [show (H : ℝ)+3 = (H+2)+1 by ring, abs_le]
  constructor <;> linarith only [lo, hi]

/-- The actual two finite bills may use different windows. Each misses at most
one unit of its own energy; together with the previous estimate this is a
uniform two-unit limit on what any such single move can change. -/
theorem bill_band {H : ℕ} (hH : 0 < H) {a : ℚ} (ha : |a| ≤ halfStep H) :
    |(row H a).bill H - (base H).bill H| < 2 := by
  have h := energy_band hH ha
  have lt : ((H : ℝ)+1/4)/(H+3) < 1 := by
    apply (div_lt_iff₀ (by positivity)).2
    linarith
  have sides := abs_lt.mp (h.trans_lt lt)
  obtain ⟨b₁,b₂⟩ := (base H).bill_encloses H
  obtain ⟨r₁,r₂⟩ := (row H a).bill_encloses H
  have band : |((row H a).bill H : ℝ) - ((base H).bill H : ℝ)| < 2 := by
    rw [abs_lt]; constructor <;> linarith only [sides.1, sides.2, b₁, b₂, r₁, r₂]
  exact_mod_cast band

/-- A short calculation on the baseline suffices for all turns up to a half
unit at the first changed address. T is independent of the billing horizon. -/
theorem all_turns_le_head {H : ℕ} (hH : 0 < H) {a : ℚ} (ha : |a| ≤ halfStep H) (T : ℕ) :
    (row H a).bill H ≤ (∑ i ∈ range T, (base H).cellCharge i) + (H : ℚ)^2/(T+1) + 1 := by
  let r := base H
  have lower (i : ℕ) : -((H : ℝ)^2/(((i : ℝ)+1)*(i+2))) ≤ -(r.cellCharge i : ℝ) := by
    have err : |1-r.value (i+1)| ≤ (H : ℚ) := by
      simpa [r, base_value] using FirstPower.error_le hH (i+1)
    have sq := pow_le_pow_left₀ (abs_nonneg _) err 2
    rw [sq_abs] at sq
    have bound := div_le_div_of_nonneg_right sq (by positivity : (0 : ℚ) ≤ ((i : ℚ)+1)*(i+2))
    apply neg_le_neg
    simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_mul, Rat.cast_add,
      Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2
        (show r.cellCharge i ≤ (H : ℚ)^2/(((i : ℚ)+1)*(i+2)) from bound)
  have tail := tail_lower r.hasSum_cellCharges.neg lower T
  simp only [sum_neg_distrib] at tail
  have move := (abs_le.mp (energy_band hH ha)).2
  have one : ((H : ℝ)+1/4)/(H+3) ≤ 1 := (div_le_iff₀ (by positivity)).2 (by linarith)
  have paid := ((row H a).bill_encloses H).1
  have realBound : ((row H a).bill H : ℝ) ≤
      (∑ i ∈ range T, (r.cellCharge i : ℝ)) + (H : ℝ)^2/(T+1) + 1 := by
    change (row H a).energy - r.energy ≤ _ at move
    linarith only [tail,move,one,paid]
  exact (Rat.cast_le (K := ℝ)).mp (by push_cast; exact realBound)

/-- An explicit sufficient rate for the mean absolute error of the classical
balanced rows. Plain convergence of that mean to zero supplies no such rate. -/
theorem square_of_mean_rate {H : ℕ} (hH : 0 < H)
    (rate : (H : ℝ)*FirstPower.meanAbsError H + 1/(4*((H : ℝ)+3)) ≤ Real.sqrt (H+1)) :
    ((row H (choice H)).bill H)^2 ≤ (H : ℚ)+1 := by
  have same : (base H).energy = (FirstPower.balancedPrefix H).energy := by
    apply (base H).hasSum_cellCharges.unique
    simpa only [cellCharge, base_value] using (FirstPower.balancedPrefix H).hasSum_cellCharges
  have b := cheapest_le_energy H
  rw [same] at b
  have mean := (div_le_iff₀ (Nat.cast_pos.mpr hH : (0 : ℝ) < H)).1
    (FirstPower.energy_div_le_meanAbs hH)
  rw [mul_comm] at mean
  have below := (b.trans (add_le_add_left mean _)).trans rate
  have sq := pow_le_pow_left₀ (Rat.cast_nonneg.mpr (bill_nonneg ..)) below 2
  rw [Real.sq_sqrt (by positivity)] at sq
  exact_mod_cast sq

/-- The observed finite unit bills would settle the independent RH target if
they could be established at arbitrarily large cutoffs. -/
theorem rh_of_late_unit (late : ∀ K : ℕ, ∃ H ≥ K, (row H (choice H)).bill H ≤ 1) :
    _root_.RiemannHypothesis := by
  apply rh_of_finite_windows
  intro m _ K
  obtain ⟨H, hK, h⟩ := late K
  exact ⟨H, row H (choice H), hK, fits H _, (pow_le_one₀ (bill_nonneg ..) h).trans
    (le_add_of_nonneg_left (Nat.cast_nonneg H))⟩

end CleanPeaches.MovingPair

#print axioms CleanPeaches.MovingPair.recover
#print axioms CleanPeaches.MovingPair.square_iff
#print axioms CleanPeaches.MovingPair.any_amount_saving
#print axioms CleanPeaches.MovingPair.exists_smaller_turn
#print axioms CleanPeaches.MovingPair.floor_reading
#print axioms CleanPeaches.MovingPair.bill_band
#print axioms CleanPeaches.MovingPair.all_turns_le_head
#print axioms CleanPeaches.MovingPair.square_of_mean_rate
#print axioms CleanPeaches.MovingPair.rh_of_late_unit
