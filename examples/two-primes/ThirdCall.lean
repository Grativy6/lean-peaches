import Carry

/-! The same failure with the original request schedule on visit three.
Two quiet visits (scheduled) and a Green request with signs +−−.
No exact location on visit three needs to be observed. -/
namespace PrimeWorkshop.Carry
open CleanPeaches.Continuation CleanPeaches.FirstDifferent
open Change TwoVisits

def prior := routes (plusMinusMinus,none,none)
def small := keep Row.paid Row.label prior
def nextGreen : List (Tail ℕ) :=
  (pool.filter fun i => firstView i == (plusMinusMinus,green)).map fun i => ⟨i,i,0⟩

theorem next_stops : nextGreen.map Tail.entry = [2,29] := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem receipts :
    prior.length = 64 ∧ small = [⟨18,0,18⟩,⟨32,0,32⟩] ∧
    keep Row.paid Row.label (join line prior nextGreen) = [⟨29,3,32⟩,⟨2,6,8⟩] ∧
    keep Row.paid Row.label (join line small nextGreen) = [⟨29,3,32⟩,⟨29,11,18⟩] := by
  decide +kernel

theorem third (b a : ℕ) :
    resolves Row.paid Row.label (join line prior nextGreen) b a ↔
      3 ≤ b ∧ b < 6 ∧ a = 32 :=
  (window _ _ receipts.2.2.1 (by decide) (by decide) b).2 a

theorem shortcut (b a : ℕ) :
    resolves Row.paid Row.label (join line small nextGreen) b a ↔
      3 ≤ b ∧ b < 11 ∧ a = 32 :=
  (window _ _ receipts.2.2.2 (by decide) (by decide) b).2 a

/-- A witness to the failure at the very first affected budget. -/
theorem missing :
    ((⟨2,6,8⟩ : Row ℕ ℕ) ∈ prior) ∧
    resolves Row.paid Row.label (join line small nextGreen) 6 32 ∧
    ¬ resolves Row.paid Row.label (join line prior nextGreen) 6 32 := by
  rw [third,shortcut]
  decide +kernel

open Lean in
run_cmd do
  let results := [``reach,``covers_of_subset,``covers_iff,``local_iff,``covers_trans,
    ``accepts_more,``continuing,``combine,``stopping,``drop_iff,``trimmed,``CleanPeaches.Continuation.smallest,``optimal,
    ``future_iff,``positive,``counts,``stop_now,``finish_later,``three_required,
    ``correct_at_74,``mistaken_at_74,``wrong_closure,``next_stops,``receipts,``third,``shortcut,``missing]
  for c in results do
    let deps ← collectAxioms c
    for ax in deps do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{c} relies on {ax}"
    logInfo m!"{c} | {deps}"
  logInfo m!"{results.length} named continuation results checked."
end PrimeWorkshop.Carry
