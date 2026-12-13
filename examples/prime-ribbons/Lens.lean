import Receiver

/-! GOLD's six channels here have the same type and a concrete
cycle. Its edges alternate swaps of the two neighboring positions.
An opposite vertex reverses the event list. -/
noncomputable section
namespace PrimeRibbon
open Route

def next : Route → Route
  | r235 => r253
  | r253 => r523
  | r523 => r532
  | r532 => r352
  | r352 => r325
  | r325 => r235

def flip (x : Steps) : Steps := (x.2.2,x.2.1,x.1)
def swapFront (x : Steps) : Steps := (x.2.1,x.1,x.2.2)
def swapBack (x : Steps) : Steps := (x.1,x.2.2,x.2.1)

theorem adjacent_swap (x : Steps) (r : Route) :
    order x (next r)=swapFront (order x r) ∨ order x (next r)=swapBack (order x r) := by
  cases r <;> first | exact .inl rfl | exact .inr rfl

theorem opposite (x : Steps) (r : Route) :
    order x (next (next (next r)))=flip (order x r) := by cases r <;> rfl

theorem reverse_area (x : Steps) : area (flip x) = -area x := by
  simp [area,flip,endpoint,det];ring

def mean (x : Steps) := (discrepancy x r235 + discrepancy x r253 +
    discrepancy x r523 + discrepancy x r532 + discrepancy x r352 + discrepancy x r325) / 6

theorem opposite_sum (x : Steps) (r : Route) :
    discrepancy x r + discrepancy x (next (next (next r))) = -2*area x := by
  rw [discrepancy,discrepancy,opposite,reverse_area]
  ring

theorem common (x : Steps) : mean x = -area x := by
  have a : discrepancy x r235 + discrepancy x r532 = -2*area x := opposite_sum x r235
  have b : discrepancy x r253 + discrepancy x r352 = -2*area x := opposite_sum x r253
  have c : discrepancy x r523 + discrepancy x r325 = -2*area x := opposite_sum x r523
  unfold mean
  linarith

theorem centered (x : Steps) (r : Route) : discrepancy x r - mean x = area (order x r) := by
  rw [common,discrepancy]; ring

theorem three_comparisons (x : Steps) (r : Route) :
    discrepancy x (next (next (next r))) - mean x = -(discrepancy x r - mean x) := by
  rw [centered,centered,opposite,reverse_area]

/-- The differences between neighboring readings recover all
three pairwise determinants, with a fixed orientation. -/
theorem recover_pairs (u v w : Pt) :
    let d := discrepancy (u,v,w)
    (d r523-d r532, d r235-d r253, d r253-d r523) = (det u v,det v w,det u w) := by
  simp only [area_rule,score,Prod.mk.injEq]; constructor
  · ring
  constructor <;> ring

#print axioms PrimeRibbon.common
#print axioms PrimeRibbon.three_comparisons
#print axioms PrimeRibbon.recover_pairs
end PrimeRibbon
