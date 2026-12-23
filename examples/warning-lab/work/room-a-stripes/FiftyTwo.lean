import StripeRoots

namespace Stripes.Frequency
open Window.Roots

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

theorem lifted : testClass 5585627535785294 53 99 54 104 201 202 201 :=
  by decide +kernel

/-- The original 53rd bit was not necessary. Either choice of it
    produces the odd loss on top of the existing even loss. -/
theorem four_at_52 {k : ℕ} (rem : k%2^52=1082027908414798) :
    (places k).card + 4 ≤ k := by
  have low : k%2^9 = 334 := by
    rw [← Nat.mod_mod_of_dvd k (pow_dvd_pow 2 (by decide : 9 ≤ 52)),rem]
    decide
  have choose : k%2^53=1082027908414798 ∨ k%2^53=5585627535785294 := by omega
  rcases choose with prev|next
  · exact four_missing_class prev
  · exact places_of_gap (both_gaps (class_split class_334 low) (class_split lifted next))

theorem independent_odd₀ : testClass 3421571718955796 53 99 54 104 201 202 201 :=
  by decide +kernel
theorem independent_odd₁ : testClass 7925171346326292 53 99 54 104 201 202 201 :=
  by decide +kernel

theorem second_odd {k : ℕ} (rem : k%2^52=3421571718955796) :
    (places k).card + 2 ≤ k := by
  have choose : k%2^53=3421571718955796 ∨ k%2^53=7925171346326292 := by omega
  apply places_of_gap
  apply le_trans _ (along _ 99 54 (by decide))
  apply lost_at
  rcases choose with left|right
  · exact class_split independent_odd₀ left
  · exact class_split independent_odd₁ right

end Stripes.Frequency
