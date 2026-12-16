import Address
import APCILeanAudit.Interface

/-! Optional APCI client. The original interface file and the public receipt
definition have different names for the same reachable decoder. -/
namespace PrimeWorkshop.APC
open PrimeWorkshop.Handle
open CleanPeaches.CorpusReceipt APCILeanAudit

theorem as_pair {X Y Z A : Type*} (trace : X → Y) (question : X → Z) (extra : X → A) :
    Decodes trace question extra ↔
      ExactOnReachable (fun x => (trace x,extra x)) question := Iff.rfl

theorem address : ExactOnReachable gap ask :=
  ⟨fun t => t.val+1,fun _ => rfl⟩

theorem handle_minimum {T : Type*} (f : Case → T) :
    ExactOnReachable f ask ↔ FiberConstant f gap := by
  rw [exactOnReachable_iff_fiberConstant]
  constructor
  · intro h x y same
    exact Nat.succ.inj (h same)
  intro h x y same
  exact congrArg (· + 1) (h same)

theorem both : ExactOnReachable (fun w => (prior w,current w)) Case.p :=
  (as_pair ..).mp read_both

theorem previous_is_short : ¬ExactOnReachable (fun w => (card w,prior w)) Case.p :=
  mt (as_pair ..).mpr earlier_insufficient

theorem latest_is_short : ¬ExactOnReachable (fun w => (card w,current w)) Case.p :=
  mt (as_pair ..).mpr later_insufficient

#print axioms as_pair
#print axioms address
#print axioms handle_minimum
#print axioms both
#print axioms previous_is_short
#print axioms latest_is_short

end PrimeWorkshop.APC
