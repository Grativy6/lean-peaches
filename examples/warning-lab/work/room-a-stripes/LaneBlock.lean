import LaneSound
import RepeatConsequences
import LaneGroup0
import LaneGroup4
import LaneGroup8
import LaneGroup12
import LaneGroup16
import LaneGroup20
import LaneGroup24
import LaneGroup28
import LaneGroup32
import LaneGroup36
import LaneGroup40

namespace Stripes.Lanes
open Window.Roots

def Slice (a b : ℕ) := ∀ j, a ≤ j → j<b → (places (twin+j)).card=twin+j

theorem part {xs : List Tree.Cover} {a : ℕ}
    (ok : verify (twin+a) xs ∧ xs.length=4) : Slice a (a+4) := by
  intro j start stop
  have read := full_range ok.1 (j-a) (by rw [ok.2];omega)
  rwa [add_assoc,Nat.add_sub_of_le start] at read

theorem merge {a b c : ℕ} (left : Slice a b) (right : Slice b c) : Slice a c := by
  intro j low high
  rcases lt_or_ge j b with old|next
  · exact left j low old
  exact right j next high

theorem twin_range : Slice 0 44 :=
  merge (part checked0) (
  merge (part checked4) (
  merge (part checked8) (
  merge (part checked12) (
  merge (part checked16) (
  merge (part checked20) (
  merge (part checked24) (
  merge (part checked28) (
  merge (part checked32) (
  merge (part checked36) (
  part checked40))))))))))

theorem twin_block : Slide.fullBlock 862346668373792835760175 :=
  fun j low => twin_range j (Nat.zero_le _) low

end Stripes.Lanes
