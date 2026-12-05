import clients.PrefixRigidity
import clients.TurnLimits

/-! # Uniform limits on every exact-prefix row in the minimum billing window

The comparison applies to all finite rational support sets and coefficients. -/

namespace CleanPeaches.MinimumWindow
open Finset MovingPair PrefixRigidity PrimeTurn ResidueRow

/-- A coarse lower bound on the amplitude of the exact-prefix baseline. -/
theorem count_le_amplitude {H : ℕ} (hH : 0 < H) :
    (H : ℚ) ≤ 4*(base H).amplitude := by
  have h : (H : ℚ) ≤ 4*freeCount H := by exact_mod_cast four_count H
  rw [base_amplitude hH]
  linarith only [h,abs_nonneg (((H+1 : ℕ):ℚ)*FirstPower.moebiusSlope H)]

theorem base_ceiling {H : ℕ} (hH : 0 < H) : (base H).window H = ⌈(base H).amplitude^2⌉₊ := by
  by_cases high : 16 ≤ H
  · have bound := count_le_amplitude hH
    have lo : (16 : ℚ) ≤ H := by exact_mod_cast high
    have pos : 0 ≤ (base H).amplitude := by unfold amplitude; positivity
    have cost : (H : ℚ) ≤ (base H).amplitude^2 := by
      nlinarith only [bound,lo,mul_nonneg pos (show 0 ≤ (base H).amplitude-4 by linarith only [bound,lo])]
    change max H _ = _
    apply max_eq_right
    exact_mod_cast cost.trans (Nat.le_ceil _)
  · interval_cases H <;> decide +kernel

/-- The integer ceiling gives less than one unit of squared-amplitude room. -/
theorem slack_product {r : ResidueRow} {H : ℕ} (hH : 0 < H)
    (same : r.window H = (base H).window H) :
    (r.amplitude-(base H).amplitude)*(r.amplitude+(base H).amplitude) < 1 := by
  have upper : r.amplitude^2 ≤ ((r.window H : ℕ):ℚ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  rw [same,base_ceiling hH] at upper
  have next := Nat.ceil_lt_add_one (sq_nonneg (base H).amplitude)
  nlinarith only [upper,next]

/-- Uniformly over every address, a same-window row fitting the prefix moves the
reading by less than four. The permitted supports may be arbitrarily large. -/
theorem reading_lt_four {r : ResidueRow} {H : ℕ} (hH : 0 < H) (fit : r.FitsThrough H)
    (same : r.window H = (base H).window H) (k : ℕ) :
    |r.value k-(base H).value k| < 4 := by
  let A := (base H).amplitude
  let d := r.amplitude-A
  have hd : 0 ≤ d := sub_nonneg.mpr (minimum_amplitude hH fit)
  have cap := slack_product (r := r) hH same
  have cost := count_le_amplitude hH
  have two : (H : ℚ)*d < 2 := by
    have nonneg := mul_nonneg (sub_nonneg.mpr cost) hd
    dsimp only [d,A] at *
    nlinarith only [cap,nonneg,sq_nonneg (r.amplitude-(base H).amplitude)]
  have hb : (1 : ℚ) ≤ H := by exact_mod_cast hH
  have small : d < 2 := by nlinarith only [two,mul_nonneg (sub_nonneg.mpr hb) hd]
  have reading := reading_price hH fit k
  rw [Nat.cast_add_one] at reading
  change _ ≤ ((H : ℚ)+1)*d at reading
  linarith only [reading,two,small]

private theorem square_difference (e d t : ℚ) (tpos : 0 < t) :
    |(e-d)^2-e^2| ≤ t*e^2+(1+1/t)*d^2 := by
  rw [abs_le]
  constructor
  · apply (mul_le_mul_iff_of_pos_left tpos).mp
    field_simp
    nlinarith only [sq_nonneg (t*e-d),mul_nonneg tpos.le (sq_nonneg d)]
  · apply (mul_le_mul_iff_of_pos_left tpos).mp
    field_simp
    nlinarith only [sq_nonneg (t*e+d)]

/-- A quantitative bound that still knows the baseline bill. Its parameter may
be chosen after seeing H and the bill. -/
theorem bill_comparison {r : ResidueRow} {H : ℕ} (hH : 0 < H) (fit : r.FitsThrough H)
    (same : r.window H = (base H).window H) {t : ℚ} (tpos : 0 < t) :
    |r.bill H-(base H).bill H| ≤ t*(base H).bill H + (1+1/t)*16/((H : ℚ)+1) := by
  let b := base H
  let W := b.window H
  let C := (1+1/t)*16
  let remaining (i : ℕ) : ℚ := 1/(((max H i : ℕ):ℚ)+1)
  have cap (i : ℕ) : |r.cellCharge i-b.cellCharge i| ≤
      t*b.cellCharge i+C*(remaining i-remaining (i+1)) := by
    by_cases early : i < H
    · have eq : remaining i=remaining (i+1) := by
        dsimp only [remaining]; rw [max_eq_left (by omega),max_eq_left (by omega)]
      rw [eq,sub_self,mul_zero,add_zero]
      simp [cellCharge,fit (i+1) (by omega) (by omega),b,base_fit H (i+1) (by omega) (by omega)]
    · let e := 1-b.value (i+1)
      let d := r.value (i+1)-b.value (i+1)
      let w : ℚ := ((i : ℚ)+1)*(i+2)
      have wpos : 0 < w := by dsimp [w]; positivity
      have tel : remaining i-remaining (i+1) = 1/w := by
        dsimp only [remaining,w]
        rw [max_eq_right (by omega),max_eq_right (by omega)]
        push_cast
        field_simp
        ring
      have d2 : d^2 ≤ 16 := by
        have z := pow_le_pow_left₀ (abs_nonneg d) (reading_lt_four hH fit same (i+1)).le 2
        rw [sq_abs] at z
        exact z.trans_eq (by norm_num)
      have s := square_difference e d t tpos
      have sq : |(e-d)^2-e^2| ≤ t*e^2+C := s.trans (add_le_add_right
        (mul_le_mul_of_nonneg_left d2 (by positivity)) _)
      have input : 1-r.value (i+1) = e-d := by dsimp [e,d]; ring
      rw [tel]
      change |(1-r.value (i+1))^2/w - e^2/w| ≤ t*(e^2/w)+C*(1/w)
      rw [input,←sub_div,abs_div,abs_of_pos wpos]
      exact (div_le_div_of_nonneg_right sq wpos.le).trans_eq (by ring)
  change |(∑ i ∈ range (r.window H),r.cellCharge i) - (∑ i ∈ range W,b.cellCharge i)| ≤
    t*(∑ i ∈ range W,b.cellCharge i) + C/((H : ℚ)+1)
  rw [same,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  have s := sum_le_sum (s := range W) (fun i _ ↦ cap i)
  rw [sum_add_distrib,←mul_sum,←mul_sum,sum_range_sub'] at s
  have start : remaining 0 = 1/((H : ℚ)+1) := by simp [remaining]
  rw [start] at s
  have positive : 0 ≤ C*remaining W := by dsimp [C,remaining]; positivity
  change (∑ i ∈ range W, |r.cellCharge i-b.cellCharge i|) ≤
    t*(∑ i ∈ range W, b.cellCharge i) + C/((H : ℚ)+1)
  rw [mul_sub,mul_one_div] at s
  linarith only [s,positive]

theorem base_bill_cap {H : ℕ} (hH : 0 < H) :
    (base H).bill H ≤ (H : ℚ)^2/(H+1) := by
  have same : (base H).energy = (FirstPower.balancedPrefix H).energy := by
    apply (base H).hasSum_cellCharges.unique
    simpa only [cellCharge,base_value] using (FirstPower.balancedPrefix H).hasSum_cellCharges
  have cap := ((base H).bill_encloses H).1.trans (same.le.trans (FirstPower.energy_le hH))
  apply (Rat.cast_le (K := ℝ)).mp
  simpa only [Rat.cast_div,Rat.cast_pow,Rat.cast_natCast,Rat.cast_add,Rat.cast_one] using cap

/-- Every same-window exact-prefix bill is within a universal additive constant of
the balanced one. This holds for any finite number of rational adjustments. -/
theorem bill_band {r : ResidueRow} {H : ℕ} (hH : 0 < H) (fit : r.FitsThrough H)
    (same : r.window H = (base H).window H) : |r.bill H-(base H).bill H| ≤ 12 := by
  have pos : 0 < (H : ℚ) := Nat.cast_pos.mpr hH
  have one : (1 : ℚ) ≤ H := by exact_mod_cast hH
  let t : ℚ := 4/H
  have tpos : 0 < t := by dsimp [t]; positivity
  have bound := bill_comparison hH fit same tpos
  apply bound.trans
  calc
    _ ≤ t*((H : ℚ)^2/(H+1))+(1+1/t)*16/(H+1) :=
      add_le_add_left (mul_le_mul_of_nonneg_left (base_bill_cap hH) tpos.le) _
    _ = (8*(H : ℚ)+16)/(H+1) := by dsimp [t]; field_simp; ring
    _ ≤ 12 := (div_le_iff₀ (by positivity)).2 (by linarith only [one])

/-- Bound any truncated sum whose first H charges vanish by a reciprocal tail. -/
theorem after_prefix {g : ℕ → ℚ} {C : ℚ} (nonneg : 0 ≤ C) (H W : ℕ)
    (early : ∀ i < H, g i = 0)
    (cap : ∀ i, H ≤ i → g i ≤ C/(((i : ℚ)+1)*(i+2))) :
    ∑ i ∈ range W, g i ≤ C/((H : ℚ)+1) := by
  let remaining (i : ℕ) := C/(((max H i : ℕ):ℚ)+1)
  have price (i : ℕ) : g i ≤ remaining i-remaining (i+1) := by
    by_cases e : i < H
    · have both : remaining i = remaining (i+1) := by
        dsimp only [remaining]; rw [max_eq_left (by omega),max_eq_left (by omega)]
      rw [early i e,both,sub_self]
    · apply (cap i (by omega)).trans_eq
      dsimp only [remaining]
      rw [max_eq_right (by omega),max_eq_right (by omega)]
      push_cast
      field_simp
      ring
  have sum := sum_le_sum (s := range W) (fun i _ ↦ price i)
  rw [sum_range_sub'] at sum
  have start : remaining 0 = C/((H : ℚ)+1) := by simp [remaining]
  rw [start] at sum
  exact sum.trans (sub_le_self _ (by dsimp [remaining]; positivity))

/-- A global saving has a necessary amplitude price, even when the alternative
grows its window and changes arbitrarily many labels. -/
theorem saving_le_amplitude {r : ResidueRow} {H : ℕ} (hH : 0 < H) (fit : r.FitsThrough H) :
    (base H).bill H-r.bill H ≤ 2*(H : ℚ)*(r.amplitude-(base H).amplitude) := by
  let b := base H
  let S := r.amplitude-b.amplitude
  let L : ℚ := H+1
  have Spos : 0 ≤ S := sub_nonneg.mpr (minimum_amplitude hH fit)
  have Lpos : 0 < L := by dsimp [L]; positivity
  have coveredCells : ∑ i ∈ range (b.window H), r.cellCharge i ≤ r.bill H :=
    sum_le_sum_of_subset_of_nonneg (range_mono (minimum_window hH fit))
      (fun i _ _ ↦ by unfold cellCharge; positivity)
  let g (i : ℕ) := b.cellCharge i-r.cellCharge i
  have zero (i : ℕ) (hi : i < H) : g i = 0 := by
    simp [g,cellCharge,b,fit (i+1) (by omega) (by omega),base_fit H (i+1) (by omega) (by omega)]
  have point (i : ℕ) (_ : H ≤ i) : g i ≤ (2*(H : ℚ)*(L*S))/(((i : ℚ)+1)*(i+2)) := by
    let e := 1-b.value (i+1)
    let d := r.value (i+1)-b.value (i+1)
    have he : |e| ≤ (H : ℚ) := by simpa [e,b,base_value] using FirstPower.error_le hH (i+1)
    have hd : |d| ≤ L*S := by simpa only [L,S,d,b,Nat.cast_add_one] using reading_price hH fit (i+1)
    have prod : |e*d| ≤ (H : ℚ)*(L*S) :=
      (abs_mul ..).le.trans (mul_le_mul he hd (abs_nonneg _) (Nat.cast_nonneg H))
    have sq : e^2-(e-d)^2 ≤ 2*(H : ℚ)*(L*S) := by
      nlinarith only [(abs_le.mp prod).2,sq_nonneg d]
    have input : 1-r.value (i+1) = e-d := by dsimp [e,d]; ring
    dsimp only [g,cellCharge]
    rw [input,←sub_div]
    exact div_le_div_of_nonneg_right sq (by positivity)
  have sold := after_prefix (by positivity : 0 ≤ 2*(H : ℚ)*(L*S)) H (b.window H) zero point
  have total : ∑ i ∈ range (b.window H), g i = b.bill H-∑ i ∈ range (b.window H), r.cellCharge i := by
    simp only [g,bill,sum_sub_distrib]
  rw [total] at sold
  have cancel : 2*(H : ℚ)*(L*S)/((H : ℚ)+1) = 2*(H : ℚ)*S := by dsimp [L]; field_simp
  rw [cancel] at sold
  change b.bill H-r.bill H ≤ 2*(H : ℚ)*S
  linarith only [sold,coveredCells]

/-- Even with full freedom to change the support, saving four additional units of
the finite bill costs more than a unit of extra window, allowing for ceiling rounding. -/
theorem saving_lt_window {r : ResidueRow} {H : ℕ} (hH : 0 < H) (fit : r.FitsThrough H) :
    (base H).bill H-r.bill H < 4*((r.window H : ℚ)-((base H).window H : ℚ)+1) := by
  let A := (base H).amplitude
  have dpos : 0 ≤ r.amplitude-A := sub_nonneg.mpr (minimum_amplitude hH fit)
  have count := count_le_amplitude hH
  have scaled : (H : ℚ)*(r.amplitude-A) ≤ 2*(r.amplitude^2-A^2) := by
    have price := mul_nonneg (sub_nonneg.mpr count) dpos
    dsimp only [A] at *
    nlinarith only [price,sq_nonneg (r.amplitude-(base H).amplitude)]
  have high : r.amplitude^2 ≤ ((r.window H : ℕ):ℚ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have rounded : ((base H).window H : ℚ) < A^2+1 := by
    rw [base_ceiling hH]
    exact Nat.ceil_lt_add_one (sq_nonneg _)
  have saved := saving_le_amplitude hH fit
  change (base H).bill H-r.bill H ≤ 2*(H : ℚ)*(r.amplitude-A) at saved
  linarith only [scaled,high,rounded,saved]

/-- Every family of exact-prefix rows kept in the minimum window has precisely
the balanced row's arbitrarily-late polynomial growth exponents, up to constants. -/
theorem rates {β : ℝ} (power : 0 ≤ β) (r : ℕ → ResidueRow)
    (fit : ∀ H, (r H).FitsThrough H) (same : ∀ H, (r H).window H=(base H).window H) :
    Refit.OftenAtPower (fun H ↦ ((r H).bill H : ℝ)) β ↔
      Refit.OftenAtPower (fun H ↦ ((base H).bill H : ℝ)) β := by
  have lift {f g : ℕ → ℝ} (close : ∀ n, 0 < n → g n ≤ f n+12) (h : Refit.OftenAtPower f β) :
      Refit.OftenAtPower g β := by
    obtain ⟨C,hC,seq⟩ := h
    refine ⟨C+12,by positivity,?_⟩
    intro K
    obtain ⟨n,late,paid⟩ := seq (max K 1)
    have pos : 0 < n := by omega
    have big : 1 ≤ ((n : ℝ)+1)^β := Real.one_le_rpow (by linarith only [Nat.cast_nonneg (α := ℝ) n]) power
    exact ⟨n,by omega,by nlinarith only [close n pos,paid,big]⟩
  have both (n : ℕ) (hn : 0 < n) :
      |((r n).bill n : ℝ)-((base n).bill n : ℝ)| ≤ 12 := by exact_mod_cast bill_band hn (fit n) (same n)
  constructor
  · exact lift fun n hn ↦ by linarith only [(abs_le.mp (both n hn)).1]
  · exact lift fun n hn ↦ by linarith only [(abs_le.mp (both n hn)).2]

end CleanPeaches.MinimumWindow
