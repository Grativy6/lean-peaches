import EEEOEEE
import CleanPeaches.Translation.Permits

/-! Two permitted clocks. Compare the evidence available to a
reader at the start with the evidence supplied at the finish. -/
namespace ClockEvidence
open CleanPeaches.CorpusReceipt CleanPeaches.Layer

structure Reading where
  paired : Bool
  start : ℕ
  finish : ℕ
  accepted : EEEOEEE.follow paired start EEEOEEE.word=some finish

def blank (_ : Reading) := ()
def route (x : Reading) := (x.paired,x.start)
def finishedAtOne (x : Reading) := x.finish=1

def first : Reading := ⟨false,40,2,by decide +kernel⟩
def second : Reading := ⟨true,40,1,by decide +kernel⟩

theorem open_at_forty :
    OpenAt Reading.start blank finishedAtOne first := by
  constructor
  · intro allow
    exact (by decide : (2 : ℕ)≠1) (allow first rfl rfl)
  intro deny
  exact deny second rfl rfl rfl

theorem clock_suffices :
    Decodes Reading.start Reading.finish Reading.paired := by
  apply (decodes_iff ..).mpr
  intro x y start clock
  have h := x.accepted
  rw [start,clock,y.accepted] at h
  exact (Option.some.inj h).symm

theorem finish_suffices : Decodes Reading.finish route blank := by
  apply (decodes_iff ..).mpr
  intro x y same _
  have a := (EEEOEEE.round_trip ..).mp x.accepted
  have b := (EEEOEEE.round_trip ..).mp y.accepted
  rw [same,b] at a
  exact (Option.some.inj a).symm

theorem answer137 (x : Reading) (ends : x.finish=137) :
    route x=(false,2920) := by
  have ok := x.accepted
  rw [ends,EEEOEEE.finish137] at ok
  exact Prod.ext ok.1 ok.2

end ClockEvidence
