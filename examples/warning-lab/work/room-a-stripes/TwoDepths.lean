import StripeOrigin

namespace Stripes.Mirror
open Window.Settling

def earlyWord : ℕ := 473939444017830175305
def lateWord : ℕ := 505980023276903266344

set_option maxRecDepth 40000
set_option maxHeartbeats 30000000

theorem word72 :
    checkTrace earlyWord 70 132 72 136 (268,268,268) (2,0,0) ∧
    checkTrace earlyWord 70 132 73 136 (268,268,268) (0,0,0) :=
  by decide +kernel

theorem word73 :
    checkTrace lateWord 71 132 72 138 (269,271,269) (2,2,0) ∧
    checkTrace lateWord 71 132 73 138 (271,271,271) (2,0,0) :=
  by decide +kernel

/-- The same address can lose at different depths under different
    allowance endings. Both statements hold for all higher bits. -/
theorem both_depths (k l : ℕ) (early : k%2^70=earlyWord) (late : l%2^71=lateWord) :
    loss (cleared k) 132 72=2 ∧ loss (cleared k) 132 73=0 ∧
    loss (cleared l) 132 72=0 ∧ loss (cleared l) 132 73=2 := by
  rw [cleared_loss,cleared_loss,cleared_loss,cleared_loss,
      (trace_law (by decide) word72.1 early).2,(trace_law (by decide) word72.2 early).2,
      (trace_law (by decide) word73.1 late).2,(trace_law (by decide) word73.2 late).2]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem example132 : loss (cleared earlyWord) 132 72=2 ∧ loss (cleared earlyWord) 132 73=0 ∧
    loss (cleared lateWord) 132 72=0 ∧ loss (cleared lateWord) 132 73=2 :=
  both_depths _ _ (by decide) (by decide)

end Stripes.Mirror
