import Mirror
import PriceOfFour

/-! Four pairs of sources with disjoint sets of disagreements.
Both members of every pair have lost exactly d entries. -/
namespace ExactCut
open Finset Seven BinarySlices.Ticket

def outer (m d x : ℕ) := x = 4*m ∨
  (x < 2*m ∧ x ≠ 1 ∧ x ≠ m ∧ x ≠ m+1) ∨ (x = 2*m+1 ∧ m < d)
def inner (m d x : ℕ) := x = 3*m+1 ∨ (x = m+1 ∧ m < d) ∨ (x = 2*m+1 ∧ m = d)

def pairIn (m d : ℕ) (zone : ℕ → Prop) :=
  ∃ (i : Model) (u v : ℕ), i ≠ 2 ∧ u+d ≤ 4*m ∧ v+d ≤ 4*m ∧
    ∀ x, ¬(x ∈ atCut m i u d ↔ x ∈ atCut m 2 v d) → zone x

theorem outer_pair {m d : ℕ} (hm : 2 ≤ m) (lo : m ≤ d) (hi : d < 2*m) :
    pairIn m d (outer m d) := by
  rcases lo.eq_or_lt with eq|lt
  · subst d
    refine ⟨0,m+1,0,by decide,by omega,by omega,?_⟩
    intro x
    simp only [a hm,c hm,outer,visible,indexOf]
    split_ifs <;> omega
  refine ⟨0,2*m-d,1,by decide,by omega,by omega,?_⟩
  intro x
  simp only [a hm,c hm,outer,visible,indexOf]
  split_ifs <;> omega

theorem inner_pair {m d : ℕ} (hm : 2 ≤ m) (lo : m ≤ d) (hi : d < 2*m) :
    pairIn m d (inner m d) := by
  rcases lo.eq_or_lt with eq|lt
  · subst d
    refine ⟨1,m,m,by decide,by omega,by omega,?_⟩
    intro x
    simp [b hm,c hm,inner,visible,indexOf]
    split_ifs <;> omega
  refine ⟨1,m+1,m,by decide,by omega,by omega,?_⟩
  intro x
  simp only [b hm,c hm,inner,visible,indexOf]
  split_ifs <;> omega

theorem reflect {m d : ℕ} (hm : 2 ≤ m) {zone : ℕ → Prop} (ok : pairIn m d zone) :
    pairIn m d (fun x => x ≤ 4*m+1 ∧ zone (flipAt m x)) := by
  obtain ⟨i,u,v,ne,hu,hv,diff⟩ := ok
  refine ⟨i,4*m-d-u,4*m-d-v,ne,by omega,by omega,?_⟩
  intro x neq
  have hx : x ≤ 4*m+1 := by
    by_contra bad
    exact neq (by simp [read hm,visible,bad])
  refine ⟨hx,diff _ ?_⟩
  rw [mirror hm hu (by unfold flipAt; omega),mirror hm hv (by unfold flipAt; omega),
    show flipAt m (flipAt m x) = x by unfold flipAt;omega]
  exact neq

theorem zones {m d : ℕ} (hm : 2 ≤ m) (x : ℕ) :
    (outer m d x → ¬inner m d x) ∧
    (x ≤ 4*m+1 → (outer m d x ∨ inner m d x) →
      ¬(outer m d (flipAt m x) ∨ inner m d (flipAt m x))) := by
  unfold outer inner flipAt
  omega
end ExactCut
