import clients.PrefixRigidity

/-! # Charging the extra cells of a dyadic midpoint

The midpoint splits each physical label's weight between the two original
rows. No candidate is billed at a guessed or truncated window. -/

namespace CleanPeaches.PaidWindow
open Finset ResidueRow MovingPair PrefixRigidity

def midpoint (r s : ResidueRow) : ResidueRow :=
  let sumRow := r.addScaled s 1
  {sumRow with weight := fun d ↦ sumRow.weight d / 2}

theorem midpoint_reading (r s : ResidueRow) (k : ℕ) :
    (midpoint r s).value k = (r.value k+s.value k)/2 := by
  let z := r.addScaled s 1
  have half : (midpoint r s).value k = (1/2 : ℚ)*z.value k := by
    unfold value rowSum
    rw [mul_sum]
    apply sum_congr rfl
    intro d _
    change (z.weight d/2)*_ = (1/2)*(z.weight d*_)
    ring
  rw [half,show z.value k = r.value k+1*s.value k from value_addScaled ..]
  ring

def dyadic (H : ℕ) := midpoint (base H) (base (2*H))

theorem dyadic_fits (H : ℕ) : (dyadic H).FitsThrough H := by
  intro k hk within
  rw [dyadic,midpoint_reading,base_fit H k hk within,base_fit (2*H) k hk (by omega)]
  norm_num

/-- Up to the longer cutoff the mixed row pays precisely one quarter of the old cell charge. -/
theorem fitted_band {H i : ℕ} (covered : i+1 ≤ 2*H) :
    (dyadic H).cellCharge i = (base H).cellCharge i / 4 := by
  simp only [cellCharge,dyadic,midpoint_reading,base_fit (2*H) (i+1) (Nat.succ_pos i) covered]
  ring

def through (r : ResidueRow) (n : ℕ) := ∑ i ∈ range n, r.cellCharge i

/-- Every added cell, starting immediately after the old last address. -/
def extra (r : ResidueRow) (oldWindow newWindow : ℕ) :=
  ∑ i ∈ range (newWindow-oldWindow), r.cellCharge (oldWindow+i)

/-- Exact net saving from a replacement that uses at least the old window. -/
theorem ledger (old next : ResidueRow) (H : ℕ) (grows : old.window H ≤ next.window H) :
    old.bill H - next.bill H = (old.bill H - through next (old.window H)) -
      extra next (old.window H) (next.window H) := by
  have split := sum_range_add next.cellCharge (old.window H) (next.window H-old.window H)
  rw [Nat.add_sub_of_le grows] at split
  change old.bill H - (∑ i ∈ range (next.window H), next.cellCharge i) = _
  rw [split]
  dsimp only [through,extra]
  ring

theorem pays_iff (old next : ResidueRow) (H : ℕ) (grows : old.window H ≤ next.window H) :
    next.bill H < old.bill H ↔ extra next (old.window H) (next.window H) <
      old.bill H - through next (old.window H) := by
  have h := ledger old next H grows
  constructor <;> intro bound <;> linarith only [h,bound]

/-- Dispersion between the two endpoint readings is the exact discount obtained
by averaging, on any declared horizon, including the new row's own window. -/
theorem midpoint_discount (r s : ResidueRow) (n : ℕ) :
    4*through (midpoint r s) n = 2*through r n+2*through s n -
      ∑ i ∈ range n, (r.value (i+1)-s.value (i+1))^2 / (((i : ℚ)+1)*(i+2)) := by
  unfold through
  rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [cellCharge,midpoint_reading]
  ring

theorem dyadic_ledger {H : ℕ} (hH : 0 < H) :
    (base H).bill H - (dyadic H).bill H =
      ((base H).bill H - through (dyadic H) ((base H).window H)) -
        extra (dyadic H) ((base H).window H) ((dyadic H).window H) :=
  ledger (base H) (dyadic H) H (minimum_window hH (dyadic_fits H))

/-- The existing two-label gradient pays for its original cells. The new row
must also cover its actual additional cells before the move yields a net saving. -/
theorem moving_ledger (H : ℕ) (a : ℚ) :
    (base H).bill H - (MovingPair.row H a).bill H =
      2*a*cross H ((base H).window H) - a^2*curvature H ((base H).window H) -
      extra (MovingPair.row H a) ((base H).window H) ((MovingPair.row H a).window H) := by
  rw [ledger (base H) (MovingPair.row H a) H (base_window_le H a)]
  have law := window_difference H ((base H).window H) a
  change through (MovingPair.row H a) ((base H).window H) - (base H).bill H = _ at law
  linarith only [law]

/-- The half-slope alternative from an occupied label b=H+1 to label 2b changes
the reading by x precisely when floor(k/b) is odd. -/
def switchRow (H : ℕ) : ResidueRow where
  support := {H+1,(H+1)*2}
  positive d hd := by
    simp only [mem_insert,mem_singleton] at hd
    omega
  weight d := if d.val = H+1 then -1 else 2

def switched (H : ℕ) (x : ℚ) := (base H).addScaled (switchRow H) x

theorem switch_reading (H k : ℕ) :
    (switchRow H).value k = ((k/(H+1)%2 : ℕ) : ℚ) := by
  let b := H+1
  let f (d : ℕ) : ℚ := (if d=b then -1 else 2)*(((k%d : ℕ):ℚ)/d)
  have pos : 0 < (b : ℚ) := by dsimp [b]; positivity
  have ne : b ≠ b*2 := by dsimp [b]; omega
  change (∑ d : ↥({b,b*2}:Finset ℕ), f d.val) = ((k/b%2 : ℕ) : ℚ)
  rw [sum_coe_sort _ f,sum_insert (by simpa only [mem_singleton] using ne),sum_singleton]
  simp only [f,ite_eq_right ne.symm,Nat.mod_mul]
  push_cast
  field_simp
  ring

theorem switch_fits (H : ℕ) (x : ℚ) : (switched H x).FitsThrough H := by
  intro k hk covered
  rw [switched,value_addScaled,switch_reading,Nat.div_eq_of_lt (by omega : k < H+1)]
  simp [base_fit H k hk covered]

/-- A signed finite head gives a lower bound on the gain in complete infinite energy.
The old and longer rows have errors at most H and 2H. The midpoint error is at most 3H/2. -/
def gain (H k : ℕ) : ℚ :=
  (1-(base H).value k)^2 - (1-(dyadic H).value k)^2

theorem energy_lower {H : ℕ} (hH : 0 < H) (scale cells : ℕ) (pos : 0 < scale) :
    ((gainUnits (gain H) scale cells : ℤ):ℝ)/scale -
      (9*(H : ℝ)^2/4)/(cells+1) ≤ (base H).energy-(dyadic H).energy := by
  have cap (k : ℕ) : -(9*(H : ℚ)^2/4) ≤ gain H k := by
    have short := FirstPower.error_le hH k
    have long := FirstPower.error_le (show 0 < 2*H by omega) k
    rw [←base_value] at short long
    push_cast at long
    have e : 1-(dyadic H).value k =
        ((1-(base H).value k)+(1-(base (2*H)).value k))/2 := by rw [dyadic,midpoint_reading]; ring
    have norm : |1-(dyadic H).value k| ≤ 3*(H : ℚ)/2 := by
      rw [e,abs_div,abs_of_nonneg (by decide : (0 : ℚ) ≤ 2)]
      apply (div_le_div_iff_of_pos_right (by decide : (0 : ℚ) < 2)).2
      linarith only [abs_add_le (1-(base H).value k) (1-(base (2*H)).value k),short,long]
    have squared := pow_le_pow_left₀ (abs_nonneg _) norm 2
    rw [sq_abs] at squared
    unfold gain
    nlinarith only [squared,sq_nonneg (1-(base H).value k)]
  have result := energy_gain_lower (base H) (dyadic H) (gain H) (fun _ ↦ rfl)
    (9*(H : ℚ)^2/4) cap scale cells pos
  simpa only [Rat.cast_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,Rat.cast_ofNat] using result

/-- This stronger, finite-only test even places the complete infinite energy
inside the given square budget. The one is the certified unseen-tail allowance. -/
theorem square_with_tail (r : ResidueRow) (H : ℕ) (paid : (r.bill H+1)^2 ≤ (H : ℚ)+1) :
    r.energy^2 ≤ (H : ℝ)+1 := by
  have full := pow_le_pow_left₀ (show 0 ≤ r.energy from sq_nonneg _)
    (r.bill_encloses H).2 2
  exact full.trans (by exact_mod_cast paid)

/-- The missing unbounded estimate stated for this one fixed construction. -/
theorem nonvanishing_of_late_square
    (paid : ∀ K : ℕ, ∃ H ≥ K, ((dyadic H).bill H)^2 ≤ (H : ℚ)+1)
    {s : ℂ} (strip : 3/4 < s.re) (offPole : s ≠ 1) : riemannZeta s ≠ 0 := by
  apply FirstPower.nonvanishing_of_square_budget _ strip offPole
  intro K
  obtain ⟨H,large,good⟩ := paid K
  exact ⟨H,dyadic H,large,dyadic_fits H,good⟩

end CleanPeaches.PaidWindow
