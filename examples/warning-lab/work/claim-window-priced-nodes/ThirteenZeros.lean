import MeterPair
import ShortTable
noncomputable section
namespace Window.Addresses
open Window.OddSurvey Finset Polynomial Window.K Window.Warning Window.Block Window.High

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000
set_option Elab.async false

theorem short_start : stopAt short137 134=13 := by
  rw [stopAt,short_numbers.2.1]

theorem future_count {y : ℕ} (prefixZero : 2^13∣y) (b : ℕ) :
    (states 137 b y).card=2816 ↔ 13≤b := by
  simpa only [short_start,short_numbers.2.2.1] using
    short_complete.exact_start (y:=y) (by rw [short_start];exact prefixZero) b

theorem future_zero (b : ℕ) : (states 137 b 0).card=2816 ↔ 13≤b :=
  future_count (dvd_zero _) b

theorem small_before {b : ℕ} (early : b<13) : (states 137 b 0).card<2816 := by
  rw [←short_numbers.2.2.1]
  exact short_complete.before (dvd_zero _) (by rw [short_start];exact early)

theorem last_pair :
    98∈short137 ∧ 2146∈short137 ∧
    rent short137 98=135 ∧ rent short137 2146=135 ∧
    radius short137 98=12 ∧ radius short137 2146=12 ∧ common 98 2146=11 := by
  decide +kernel

theorem rest_paid : ∀ j∈short137.erase 2146,
    rent short137 j+radius (short137.erase 2146) j≤146 := by decide +kernel

theorem twelve_count : (states 137 12 0).card=2560 := by
  obtain ⟨a,b,c,d,_,_,e⟩ := last_pair
  refine meter_pair (q:=256) short_complete a b (by decide) ?_ ?_ ?_ rest_paid
    short_numbers.2.2.1 ?_ (by decide)
  · rw [short_numbers.2.1]
  · rw [lengths,c,e]
  · rw [lengths,d,e]
  · rw [d];decide

end Window.Addresses
