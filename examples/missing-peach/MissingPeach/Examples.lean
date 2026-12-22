import MissingPeach.Minimal
import MissingPeach.Capacity

/-!
Four possible document labels A, B, C, D. The hidden histories delete A
at the front or D in the middle. Both leave [B,C]. The input lists have no
duplicates, and there is no claim that all four documents originally occurred.
-/
namespace MissingPeach.Examples
open History

abbrev Doc := Fin 4
def a : Doc := 0
def b : Doc := 1
def c : Doc := 2
def d : Doc := 3

def missingA : History Doc := ⟨[], [b,c], some a, by decide, by simp [a,b,c]⟩
def missingD : History Doc := ⟨[b], [c], some d, by decide, by simp [b,c,d]⟩
def untouched : History Doc := keep [b,c] (by decide)

theorem three_histories :
    missingA.before = [a,b,c] ∧ missingD.before = [b,d,c] ∧
    missingA.after = untouched.after ∧ missingD.after = untouched.after ∧
    observe parity missingA = observe parity missingD ∧
    observe parity missingA ≠ observe parity untouched := by decide

theorem hidden_identity :
    Knows (observe parity) (fun h => h.lost.isSome) (observe parity missingA) true ∧
      ¬ (∃ i, Knows (observe parity) lost (observe parity missingA) (some i)) := by
  apply (ambiguous_here_iff (parity_detects Doc) missingA rfl).mpr
  exact ⟨a, d, by decide, by decide, by decide⟩

theorem both_recovered_with_checksum :
    identify (observe checksum missingA) = some a ∧
    identify (observe checksum missingD) = some d ∧
    identify (observe checksum untouched) = none := by decide

/-- With [B,C,D] surviving, a detected deletion can only mean A. -/
def lastCandidate : History Doc :=
  dropHead a [b,c,d] (by decide) (by decide)

theorem identity_visible_here :
    Knows (observe parity) lost (observe parity lastCandidate) (some a) := by
  apply (unique_here_iff (parity_detects Doc) lastCandidate rfl a).mpr
  decide

/-- The checksum recovers a label, not its original position. -/
def otherPosition : History Doc := ⟨[b,c], [], some a, by decide, by simp [a,b,c]⟩

theorem position_still_hidden :
    missingA.before ≠ otherPosition.before ∧
    observe checksum missingA = observe checksum otherPosition ∧
    missingA.lost = otherPosition.lost := by decide

/-- Outside the model, removing two items can go undetected. -/
theorem two_deletions_can_hide : parity [a,b,c,d] = parity [b,c] := by decide

end MissingPeach.Examples
