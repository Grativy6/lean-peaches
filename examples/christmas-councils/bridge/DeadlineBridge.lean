import UnderTheThumb
import NaturesVeto

/-! Optional comparison with Nature's Veto (Peachédex 160).
    Covers act only on actual votes in the new model. The visible record
    admits exactly the same truths as the earlier model at s+m delays. -/

namespace Thumb

theorem original_iff (b : Bool) (k s : Nat) (u : Board) :
    Original b k s u ↔ Deadline.Fits b k s u := by
  have e := delay_equivalence b k s 0 u
  rw [Nat.add_zero] at e
  rw [← e, fits_iff, Deadline.fits_iff]
  rfl

theorem deadline_bridge (b : Bool) (k s m : Nat) (v : Board) :
    Fits b k s m v ↔ Deadline.Fits b k (s+m) v :=
  (delay_equivalence ..).trans (original_iff ..)

theorem identical_rules (scope : Board → Prop) (k s m : Nat) (rule : Board → Bool) :
    Correct scope k s m rule ↔ Deadline.Correct scope k (s+m) rule := by
  simp only [Correct, Deadline.Correct, deadline_bridge]

end Thumb
