import Replacement

namespace ExactCut
open Finset Seven BinarySlices.Ticket

def flipAt (m x : ℕ) := 4*m+1-x

theorem mirror {m s d x : ℕ} (hm : 2 ≤ m) (fit : s+d ≤ 4*m)
    (hx : x ≤ 4*m+1) (i : Model) :
    x ∈ atCut m i s d ↔ flipAt m x ∈ atCut m i (4*m-d-s) d := by
  have h := bounds hm i
  simp only [read hm,visible,indexOf,flipAt]
  split_ifs <;> omega

theorem reversed {m d : ℕ} (hm : 2 ≤ m) {q : Finset ℕ}
    (good : separates m d q) (inside : ∀ x ∈ q, x ≤ 4*m+1) :
    separates m d (q.image (flipAt m)) := by
  intro i j r t hr ht same
  obtain ⟨u,hu,rfl⟩ := (lists hm i r).mp hr
  obtain ⟨v,hv,rfl⟩ := (lists hm j t).mp ht
  apply good i j _ _ ((lists hm i _).mpr ⟨4*m-d-u,by omega,rfl⟩)
    ((lists hm j _).mpr ⟨4*m-d-v,by omega,rfl⟩)
  intro x hx
  have h := same _ (mem_image_of_mem _ hx)
  have y := inside x hx
  rw [mirror hm hu (by unfold flipAt; omega),mirror hm hv (by unfold flipAt; omega),
    show flipAt m (flipAt m x) = x by unfold flipAt;omega] at h
  exact h

theorem other {m : ℕ} (hm : 2 ≤ m) : separates m (m+1) {4*m,3*m+1,m,2*m} := by
  have h := reversed hm (special hm) (by
    intro x hx
    simp [swap] at hx
    omega)
  simpa [swap,flipAt,show 4*m+1-m = 3*m+1 by omega,
    show 4*m+1-(3*m+1) = m by omega,show 4*m+1-(2*m+1) = 2*m by omega] using h

theorem one_of_three {m d : ℕ} (hm : 2 ≤ m) (small : d < 2*m) :
    separates m d {1,m,3*m+1,4*m} := stable hm small
end ExactCut
