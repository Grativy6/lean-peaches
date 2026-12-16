import FirstPrices

/-! What an observed prime tells us about its origin. -/
namespace BinarySlices
open Finset

theorem only_source {n : ℕ} {w : ℕ → ℝ} {A R : Finset ℕ}
    (sep : apart w (range n) 1) (inside : R ⊆ range n)
    (sub : A ⊆ range n) (answer : mass w A = mass w R) : A = R :=
  distinct one_pos sep (mem_powerset.mpr sub) (mem_powerset.mpr inside) answer

/-- Even the complete prime report cannot distinguish a single 17
from the sum 2+3+4+8. The third design has no way to produce 17. -/
theorem ways_to_seventeen :
    primeView (spectrum edge (range 5)) = primeView (spectrum (twice 3) (range 5)) ∧
    (∀ A ⊆ range 5, mass edge A = 17 ↔ A = range 4) ∧
    (∀ A ⊆ range 5, mass (twice 3) A = 17 ↔ A = {4}) ∧
    (∀ A ⊆ range 5, mass (bumped 4 2) A ≠ 17) := by
  have e : mass edge (range 4) = 17 := by
    rw [(edge_works 4 (by decide)).1]
    norm_num
  have t : mass (twice 3) {4} = 17 := by norm_num [mass,twice,bumped]
  refine ⟨(Ticket.zero_one (by decide : 2 ≤ 3)).mpr (by decide +kernel),?_,?_,?_⟩
  · intro A sub
    exact ⟨fun h => only_source (edge_works 5 (by decide)).2 (by decide)
      sub (h.trans e.symm),fun eq => eq.symm ▸ e⟩
  · intro A sub
    exact ⟨fun h => only_source (twice_sep 3) (by decide)
      sub (h.trans t.symm),fun eq => eq.symm ▸ t⟩
  intro A sub h
  apply seventeen.2
  exact ⟨by decide +kernel,attained.mpr ⟨A,sub,by simpa using h⟩⟩

#print axioms ways_to_seventeen
end BinarySlices
