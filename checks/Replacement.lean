import CleanPeaches.Translation
import Lean.Util.CollectAxioms

/-! The three readings in examples/receipts/three-clocks.json, taken
as a finite table. The separate Collatz example establishes its entries. -/
namespace ReplacementExample

open CleanPeaches.Layer CleanPeaches.CorpusReceipt

inductive Row
  | positive | checkpoint | unit

def reading (_ : Row) := (236201 : Nat)
def hidden (_ : Row) := ()
def first : Row → Nat
  | .positive => 0
  | .checkpoint => 42
  | .unit => 3

def byTick (t : Nat) (r : Row) := first r ≤ t

def possibleAt (t : Nat) : Prop :=
  ∃ report, Decodes reading report hidden ∧
    (∀ x, byTick 0 x → report x) ∧ (∀ x, report x → byTick t x)

theorem cannot_keep_at_three : ¬ possibleAt 3 := by
  apply (no_replacement_iff reading hidden (byTick 0) (byTick 3)).mpr
  exact ⟨.positive, .checkpoint, rfl, rfl, Nat.le_refl _, by simp [byTick, first]⟩

theorem can_keep_at_forty_two : possibleAt 42 := by
  apply (replacement_iff reading hidden (byTick 0) (byTick 42)).mpr
  intro _ _ y _ _
  cases y <;> simp [byTick, first]

end ReplacementExample

open Lean Elab Command in
run_cmd do
  let results := [
    ``CleanPeaches.Layer.possible_readable, ``CleanPeaches.Layer.least,
    ``CleanPeaches.Layer.possible_iff_permits, ``CleanPeaches.Layer.replacement_bounds,
    ``CleanPeaches.Layer.replacement_iff, ``CleanPeaches.Layer.no_replacement_iff,
    ``ReplacementExample.cannot_keep_at_three, ``ReplacementExample.can_keep_at_forty_two]
  for claim in results do
    let deps ← collectAxioms claim
    for ax in deps do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{claim} relies on {ax}"
    logInfo m!"{claim} | {deps}"
