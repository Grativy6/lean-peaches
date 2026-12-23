import DegreeParity
import FiniteCriterion

namespace Stripes.Density
open Window.Roots Window.Settling

/-- No separate assumption about simplicity, moments, or order growth.
    The three local checks in DegreeParity remain hypotheses. -/
theorem even_of_checks {k : ℕ} (small : k < 2^72) (checks : LocalChecks k) :
    Even (k-(places k).card) := Phase.even_of_evidence (evidence checks) small

theorem local_pair_of_checks {k a d : ℕ} (checks : LocalChecks k)
    (lo : a < 2^d) (within : k < 2^72 ∨ d ≤ 2^64) :
    loss (cleared k) a d = 0 ∨ loss (cleared k) a d = 2 := by
  have h := (evidence checks).pair_only lo within
  dsimp only at h
  unfold loss
  omega

end Stripes.Density
