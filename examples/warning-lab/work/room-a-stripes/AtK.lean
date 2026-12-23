import Lookup
import FourExact

namespace Stripes.Tree
open Window.Roots

/-- Read an input's low bits. The returned width is part of the answer. -/
def address (n : ℕ) := query K 0 0 n Example.part0d0

/-- At the returned width the indicated residue has exactly one
    binary root for true, and none for false. -/
theorem address_iff (n : ℕ) : Correct K n (address n) := by
  apply complete_lookup Example.part0d0_ok
  rw [Example.totals]
  have h : (places K).card + 4 ≤ K := four_missing
  dsimp only
  omega

theorem empty_99 : ¬∃ z, Matches K 99 55 z := by
  have h := address_iff 99
  rw [show address 99=(55,false) by decide +kernel] at h
  exact h

theorem unique_64 : ∃! z, Matches K 64 50 z := by
  have h := address_iff 64
  rw [show address 64=(50,true) by decide +kernel] at h
  exact h

theorem reserved : ∃! z, Matches K 1681428156776480 51 z := by
  have h := address_iff 1681428156776480
  rw [show address 1681428156776480=(51,true) by decide +kernel] at h
  exact h

end Stripes.Tree
