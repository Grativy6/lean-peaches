import Postcard
import CleanPeaches.Translation.Permits

/-! The same bare word under two different fourth questions. Two replies
in the final batch may still be blank, even after four definite answers. -/
namespace Mailing
open CleanPeaches.Layer CleanPeaches.CorpusReceipt

def splitList : Batch := fun x => if x.1 = 0 ∨ x.2 = false then 1 else 0
def aligned : Batch := deal 4
def description (m : Batch) :=
  [m (0,false),m (0,true),m (1,false),m (1,true),m (2,false),m (2,true)]

theorem lists : description splitList = [1,1,1,0,1,0] ∧
    description aligned = [1,1,1,1,0,0] ∧
    starts 0 3 3 (deal 3) ∧ ¬starts 0 3 3 splitList ∧ starts 0 3 3 aligned := by
  simp only [postcard_iff]
  unfold apart twice complete
  decide +kernel

def heardFour (last : Slot) (w : World) :=
  [yes w (0,false),yes w (0,true),yes w (1,false),yes w last]
def word := [true,true,false,false]
def fromB : World := (1,some (2,false))
def fromC : World := (2,some (1,false))
def target (w : World) := w.1 = 1

theorem slip : heardFour (2,false) fromB = word ∧ heardFour (2,false) fromC = word ∧
    heardFour (1,true) fromB = word ∧
    (∀ w, heardFour (1,true) w = word → w.1 = 1) := by decide +kernel

theorem open_case :
    OpenAt (heardFour (2,false)) (fun _ => ()) target fromB ∧
    ¬Decodes (heardFour (2,false)) target (fun _ => ()) :=
  that_does_not_follow (x:=fromB) (y:=fromC)
    (slip.1.trans slip.2.1.symm) rfl rfl (by unfold target; decide)

theorem settled_case : Permits (heardFour (1,true)) (fun _ => ()) target fromB :=
  fun w eq _ => slip.2.2.2 w (eq.trans slip.2.2.1)

theorem six_checks : ∀ e ∈ ([0,1,2,3,4,5] : List ℕ),
    (e+1+extra (e+1)) = [3,4,6,7,9,10][e]?.getD 0 := by decide +kernel

#print axioms lists
#print axioms open_case
#print axioms settled_case
end Mailing
