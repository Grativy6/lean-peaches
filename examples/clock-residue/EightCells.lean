import FourDirections

/- Positive control selected after looking at the band.
   All histories count. Only the following eight cells vote Yes. -/
namespace EightCells
open Readings Pressure BranchProof

def chosen : List Point := [(15,15),(15,13),(14,14),(14,13),(16,11),(13,12),(15,10),(12,8)]
def ballot (p : Point) := decide (p ∈ chosen)

theorem fit (a : Label) :
    event a ballot true = 1751763133921230848 ∧
    CompareTail.hit (event a ballot true) (17^16) := by
  have e : event a ballot true=listed a chosen := by
    simp [event,ballot,listed]
  rw [e,valid_sum a (xs:=chosen) (by decide)]
  unfold CompareTail.hit
  decide

/-- Observing only one clock is ruled out too. The other coordinate
    would have no effect and both of its monotonicities would hold. -/
theorem both_required (a : Label) (p : Event)
    (h : CompareTail.hit (event a p true) (17^16)) :
    ¬ respects .later p ∧ ¬ respects .earlier p ∧
    ¬ respects .more p ∧ ¬ respects .fewer p :=
  ⟨fun v => FourDirections.later a p v h,
   fun v => FourDirections.earlier a p v h,
   fun v => FourDirections.more a p v h,
   fun v => FourDirections.fewer a p v h⟩

theorem no_single (a : Label) (p : Nat → Bool) :
    ¬ CompareTail.hit (event a (fun x => p x.1) true) (17^16) ∧
    ¬ CompareTail.hit (event a (fun x => p x.2) true) (17^16) := by
  constructor
  · apply FourDirections.more
    intro x y m xyes
    simp only [implies,Bool.and_eq_true,decide_eq_true_eq] at m
    exact (congrArg p m.2.1).symm.trans xyes
  · apply FourDirections.later
    intro x y m xyes
    simp only [implies,Bool.and_eq_true,decide_eq_true_eq] at m
    exact (congrArg p m.2.1).symm.trans xyes

end EightCells
