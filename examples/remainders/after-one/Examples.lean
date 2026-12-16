import Alphabet

/-! Concrete controls use the public record directly. Named slots are
never identified merely because their values coincide. -/
namespace PrimeWorkshop.Common
open CleanPeaches.Residue

theorem unseen :
    summarize [0,2,5] = some (make 1 20) ∧
    summarize [2,5] = some (make 3 20) ∧
    summarize [0,5] = some (make 5 20) ∧
    summarize [0,2] = some (make 2 20) ∧
    20 ∉ [0,2,5] := by decide +kernel

theorem five_records :
    summarize [0,15,21,35,1] = some (make 1 0) ∧
    summarize [15,21,35,1] = some (make 2 1) ∧
    summarize [0,21,35,1] = some (make 1 0) ∧
    summarize [0,15,35,1] = some (make 1 0) ∧
    summarize [0,15,21,1] = some (make 1 0) ∧
    summarize [0,15,21,35] = some (make 1 0) := by decide +kernel

/-- One extra identical occurrence changes the withdrawal promise. -/
theorem copies :
    summarize [0,2,5] = summarize [0,2,5,5] ∧
    summarize [0,2] = some (make 2 0) ∧
    summarize [0,2,5] = some (make 1 0) ∧
    summarize [0,2] ≠ summarize [0,2,5] := by decide +kernel

/-- The two triples are indistinguishable even after dropping one name,
but dropping two names can expose a different last exact value. -/
theorem one_is_the_limit :
    summarize [0,2,5] = summarize [30,32,35] ∧
    summarize [2,5] = summarize [32,35] ∧
    summarize [0,5] = summarize [30,35] ∧
    summarize [0,2] = summarize [30,32] ∧
    summarize [5] ≠ summarize [35] := by decide +kernel

theorem no_pair_base :
    ¬ ∃ z : ℕ, summarize [2] = some (make 0 z) ∧ summarize [5] = some (make 0 z) := by
  rintro ⟨z,a,b⟩
  exact (by decide +kernel : summarize [2] ≠ summarize [5]) (a.trans b.symm)

#print axioms unseen
#print axioms five_records
#print axioms copies
#print axioms one_is_the_limit
#print axioms no_pair_base
end PrimeWorkshop.Common
