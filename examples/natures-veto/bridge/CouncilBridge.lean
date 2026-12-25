import Council
import NaturesVeto

/-! Optional cross-check against Who Gets the Veto? (Peachédex 159).
    Both models agree on every visible record for every choice of budgets.
    No result in NaturesVeto depends on the earlier module. -/

namespace Deadline

theorem council_bridge (b : Bool) (k s : Nat) (v : Board) :
    Fits b k s v ↔ Council.Possible b k s v := by
  rw [fits_iff, Council.possible_iff]
  unfold votes missing Council.blank
  omega

theorem same_rules (n k s : Nat) (g : Board → Bool) :
    Correct (seats n) k s g ↔ Council.Correct n k s g := by
  simp only [Correct, seats, Council.Correct, council_bridge]

end Deadline
