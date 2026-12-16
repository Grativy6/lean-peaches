import Transport
import CleanPeaches.Translation.Permits

/-! The pair shown on the dial. Neither the record length nor any
function of it can rescue this particular table at 21. -/
namespace SevenCounters
open CleanPeaches.Layer CleanPeaches.CorpusReceipt

def cutZero := trial 1 0 0 (by decide +kernel)
def smallScore (q : ℕ) (x : Case 0) := residue shortTable q x.val.2

theorem gap21 :
    signed shortTable first.val.2 = 13 ∧ signed shortTable cutZero.val.2 = 34 ∧
    countLost first = 1 ∧ countLost cutZero = 1 ∧
    smallScore 20 first ≠ smallScore 20 cutZero ∧
    smallScore 21 first = smallScore 21 cutZero ∧
    smallScore 22 first ≠ smallScore 22 cutZero := by decide +kernel

theorem still_open {T : Type} (tag : ℕ → T) :
    OpenAt (smallScore 21) (fun x => tag (countLost x)) (fun x => who x = 0) first ∧
    ¬ Decodes (smallScore 21) (fun x => who x = 0) (fun x => tag (countLost x)) := by
  obtain ⟨_,_,a,b,_,eq,_⟩ := gap21
  exact that_does_not_follow (x:=first) (y:=cutZero) eq
    (congrArg tag (a.trans b.symm)) rfl (by decide)

#print axioms still_open
end SevenCounters
