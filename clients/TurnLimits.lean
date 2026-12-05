import clients.WindowBand
import CleanPeaches.RefitBudget

/-! A guaranteed strictly better turn can be arbitrarily small. Quantify the
limitation of this mechanism under the worksheet's half-step bound. -/

namespace CleanPeaches.PrimeTurn
open MovingPair

/-- A nonzero signed gradient and room below the ceiling give descent inside any positive radius. -/
theorem tiny_descent_of {H : ℕ} (slack : (base H).amplitude^2 < ((base H).window H : ℚ))
    (signal : cross H ((base H).window H) ≠ 0) {ε : ℚ} (hε : 0 < ε) :
    ∃ a : ℚ, 0 < |a| ∧ |a| ≤ ε ∧ |a| ≤ halfStep H ∧ (row H a).FitsThrough H ∧
      (row H a).window H = (base H).window H ∧ (row H a).bill H < (base H).bill H := by
  obtain ⟨r,hr,room⟩ := positive_radius slack
  have hh : 0 < halfStep H := by unfold halfStep; positivity
  let t := min r (min ε (halfStep H))
  have ht : 0 < t := lt_min hr (lt_min hε hh)
  have tr : t ≤ r := min_le_left ..
  have fit : (row H t).window H ≤ (base H).window H :=
    (window_mono H (by simpa [abs_of_pos ht,abs_of_pos hr] using tr)).trans room
  obtain ⟨a,ha,atMost,better⟩ := exists_smaller_turn H ht fit
    signal
  have inner : t ≤ min ε (halfStep H) := min_le_right ..
  refine ⟨a,ha,atMost.trans (inner.trans (min_le_left ..)),atMost.trans (inner.trans (min_le_right ..)),
    fits H a,?_,better⟩
  exact le_antisymm ((window_mono H (by simpa [abs_of_pos ht] using atMost)).trans fit)
    (base_window_le H a)

/-- Every sufficiently late row can be improved within any requested positive
radius, including the worksheet's half-step radius. -/
theorem tiny_descent {H : ℕ} (late : 3944196 ≤ H) {ε : ℚ} (hε : 0 < ε) :
    ∃ a : ℚ, 0 < |a| ∧ |a| ≤ ε ∧ |a| ≤ halfStep H ∧ (row H a).FitsThrough H ∧
      (row H a).window H = (base H).window H ∧ (row H a).bill H < (base H).bill H :=
  tiny_descent_of (window_slack (by omega)) (cross_ne_zero (by omega)
    (actual_band late).1 (actual_band late).2) hε

private theorem transfer {f g : ℕ → ℝ} {β : ℝ} (power : 0 ≤ β)
    (close : ∀ n, 0 < n → g n ≤ f n + 2) (h : Refit.OftenAtPower f β) :
    Refit.OftenAtPower g β := by
  obtain ⟨C,hC,seq⟩ := h
  refine ⟨C+2,by positivity,?_⟩
  intro K
  obtain ⟨n,late,bound⟩ := seq (max K 1)
  have pos : 0 < n := by omega
  have scale : 1 ≤ ((n : ℝ)+1)^β := Real.one_le_rpow (by linarith only [Nat.cast_nonneg (α := ℝ) n]) power
  exact ⟨n,by omega, by nlinarith only [close n pos,bound,scale]⟩

/-- In every nonnegative power class, moving these same two labels by at most
a half-step preserves the existence of arbitrarily late bounds up to a constant.
This includes all rules for choosing the sign and size of the turn. -/
theorem same_power {β : ℝ} (power : 0 ≤ β) (a : ℕ → ℚ) (size : ∀ H, |a H| ≤ halfStep H) :
    Refit.OftenAtPower (fun H ↦ ((row H (a H)).bill H : ℝ)) β ↔
      Refit.OftenAtPower (fun H ↦ ((base H).bill H : ℝ)) β := by
  have band (H : ℕ) (hH : 0 < H) :
      |((row H (a H)).bill H : ℝ) - ((base H).bill H : ℝ)| < 2 := by
    exact_mod_cast bill_band hH (size H)
  constructor
  · exact transfer power fun H hH ↦ by linarith only [(abs_lt.mp (band H hH)).1]
  · exact transfer power fun H hH ↦ by linarith only [(abs_lt.mp (band H hH)).2]

end CleanPeaches.PrimeTurn
