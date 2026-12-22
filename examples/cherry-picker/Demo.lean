import CherryPicker

/-!
Four labelled trials, two reported. Each row is true.
The same visible half has a lower, equal, or higher pass rate.
-/
open CherryPicker
namespace Example

def paper : Report := [some true, some false, none, none]
def high : Batch := [true, false, true, true]
def tie : Batch := [true, false, true, false]
def low : Batch := [true, false, false, false]

theorem valid (a b : Bool) : Valid 4 2 [true,false,a,b] paper :=
  ⟨rfl,.keep _ (.keep _ (.hide _ (.hide _ .nil))),by decide,by decide⟩

theorem three_truths : Valid 4 2 high paper ∧ Valid 4 2 tie paper ∧
    Valid 4 2 low paper ∧ ¬Hidden high paper ∧ Hidden tie paper ∧ Hidden low paper ∧
    ¬Inflated high paper ∧ ¬Inflated tie paper ∧ Inflated low paper :=
  ⟨valid _ _, valid _ _, valid _ _, by unfold Hidden; decide,
   by unfold Hidden; decide, by unfold Hidden; decide, by unfold Inflated; decide,
   by unfold Inflated; decide, by unfold Inflated; decide⟩

theorem one_bit_impossible :
    ¬ ∃ tag : Batch → Fin 2, Works 4 2 tag Inflated := by
  rw [price_iff 4 2 2 (by decide) _ (.inr rfl)]
  decide

theorem three_states_suffice :
    ∃ tag : Batch → Fin 3, Works 4 2 tag Hidden ∧ Works 4 2 tag Inflated :=
  (both_iff 4 2 3 (by decide)).mpr (by decide)

/-- A single realised decision can be shared by opposite policies. -/
def neverInclude : Policy.Rule Unit := fun _ _ => false
def publishPasses : Policy.Rule Unit := fun _ result => result
def onlyFailures : Unit → Bool → Prop := fun _ result => result = false

theorem same_actual_decision :
    Policy.replies onlyFailures neverInclude = Policy.replies onlyFailures publishPasses ∧
    ¬ Policy.PrefersPass neverInclude ∧ Policy.PrefersPass publishPasses := by
  refine ⟨?_,?_,⟨(),rfl,rfl⟩⟩
  · funext z
    exact (show z.val.2 = false from z.property).symm
  · simp [Policy.PrefersPass,neverInclude]

def row (a : Batch) : String :=
  let t := save 3 (by decide) a
  s!"{a.count true}/4    1/2       {t.val}      {missing t paper}       {hiddenFlag t paper}     {rateFlag 4 t paper}"

#eval IO.println "Full   Report   Tag   Hidden   Any?      Rate up?"
#eval IO.println (row high)
#eval IO.println (row tie)
#eval IO.println (row low)

#print axioms CherryPicker.optimal_hidden_iff
#print axioms CherryPicker.optimal_rate_iff
#print axioms CherryPicker.Policy.witness_iff
#print axioms CherryPicker.Policy.coverage_iff
end Example
