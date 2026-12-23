import Reach16
import Advance

namespace Window.Warning.Lift
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

-- Starting just after the first two-swap hit must preserve the second.
theorem catch_ninety :
    orbit 1 6 0 = 6 ∧ orbit 1 6 1 = 26 ∧ orbit 1 6 2 = 90 ∧ orbit 1 6 3 = 90 := by
  decide +kernel

theorem catches_second : Extra 90 2 ∧ ¬ Extra 26 2 := by
  have eq : jump 1 90 = 90 := by decide +kernel
  have ne : jump 1 26 ≠ 26 := by decide +kernel
  exact ⟨(jump_iff 1 90 (by decide)).mp eq,
    fun h => ne ((jump_iff 1 26 (by decide)).mpr h)⟩

theorem after_thirty_three :
    jump 4 33 = 33 ∧ needBits 4 34 = 33 ∧ jump 4 34 = 2881672198 := by
  decide +kernel

-- At k=16 and b=1, two real starts agree for fifteen instants.
-- Their sixteenth public readings are opposite.
theorem one_more_sample :
    (∀ j, j < 15 → Trace 16 1 1 j = Trace 16 1 2 j) ∧
    Trace 16 1 1 15 = 0 ∧ Trace 16 1 2 15 = 1 := by
  refine ⟨fun j hj => (last_needed 16 (by decide)).1 j (by omega),?_⟩
  unfold Trace
  rw [Window.K.saturated 16 16 (by decide)]
  have e := Window.K.complementary 16 0
  rw [Window.K.zero_limit] at e
  change 2^16 % 2 = 0 ∧ Window.K.ways 17 16 % 2 = 1
  change Window.K.ways 17 16 + 1 = 131072 at e
  omega

end Window.Warning.Lift
