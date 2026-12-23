import StripeRoots

namespace Stripes.Longest
open Window.Roots

/-- The two translated blocks have the same 14 low bits as 6063. -/
def neighbors : List Row := [
  ⟨22478,15,906,11,24,37,38,37⟩,
  ⟨38862,16,906,12,26,43,43,43⟩]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem neighbor_tests : neighbors.all Row.valid := by decide +kernel

theorem next_loss {s : ℕ} (low : s%16384=6063) (changed : s%65536≠6063) :
    (places (s+31)).card+2 ≤ s+31 := by
  obtain ⟨u,ok,rem⟩ : ∃ u ∈ neighbors, (s+31)%2^u.bits=u.b := by
    by_cases one : s%32768=22447
    · exact ⟨⟨22478,15,906,11,24,37,38,37⟩,by simp [neighbors],
        by change (s+31)%32768=22478;omega⟩
    exact ⟨⟨38862,16,906,12,26,43,43,43⟩,by simp [neighbors],
      by change (s+31)%65536=38862;omega⟩
  have h := List.all_eq_true.mp neighbor_tests u ok
  simp only [Row.valid,Bool.and_eq_true,decide_eq_true_eq] at h
  exact places_of_gap ((lost_at (class_split h.2 rem)).trans (along _ _ _ h.1))

theorem next_required {s : ℕ} (low : s%16384=6063)
    (full : ∀ j < 44, (places (s+j)).card=s+j) : s%65536=6063 := by
  by_contra bad
  have missing := next_loss low bad
  rw [full 31 (by decide)] at missing
  omega

theorem cannot_base_one_higher :
    (places 22478).card+2 ≤ 22478 ∧ (places 38862).card+2 ≤ 38862 :=
  ⟨next_loss (s:=22447) (by decide) (by decide),
   next_loss (s:=38831) (by decide) (by decide)⟩

end Stripes.Longest
