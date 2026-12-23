import ExampleTree
import TreeCount

namespace Stripes
open Window.Roots

/-- The lower bound counts one separate root per certified address.
    It does not use the four-degree upper bound. -/
theorem many_at_K : 1082027908414794 ≤ (places 1082027908414798).card := by
  have low := Tree.certificate_lower Tree.Example.part0d0_ok
  rw [Tree.Example.totals] at low
  unfold K at low
  dsimp only at low
  omega

/-- Exact count at the concrete simultaneous loss. -/
theorem four_exact : (places 1082027908414798).card = 1082027908414794 := by
  have upper := four_missing
  have lower := many_at_K
  omega

end Stripes
