import Questions

/-! A fixed menu has to ask both endpoints of two natural pairs. -/
namespace Seven
open Finset BinarySlices.Ticket

def separates (m e : ℕ) (q : Finset ℕ) :=
  ∀ i j r s, stretch e (row m i) r → stretch e (row m j) s →
    (∀ x ∈ q, x ∈ r ↔ x ∈ s) → i = j

theorem enough {m e : ℕ} (hm : 2 ≤ m) (small : e < 2*m) :
    separates m e {1,4*m,m,3*m+1} := by
  intro i j r s a b h
  rw [← three hm small a,← three hm small b]
  unfold readBack
  simp only [h 1 (by simp),h (4*m) (by simp),h m (by simp),h (3*m+1) (by simp)]

theorem unseen {m : ℕ} {q : Finset ℕ} {i : Model} (bad : ¬holes m i ⊆ q) :
    ∃ y, ∀ x ∈ q, x ≠ y ↔ x ∉ holes m i := by
  by_cases l : left m i ∈ q
  · have u : right m i ∉ q := fun h => bad (by
      intro x hx
      simp [holes] at hx
      rcases hx with rfl|rfl <;> assumption)
    exact ⟨left m i,fun x hx => by simp [holes,show x ≠ right m i from ne_of_mem_of_not_mem hx u]⟩
  exact ⟨right m i,fun x hx => by simp [holes,show x ≠ left m i from ne_of_mem_of_not_mem hx l]⟩

theorem required {m e : ℕ} (he : 1 ≤ e) {q : Finset ℕ} (ok : separates m e q)
    (i j : Model) (d : i ≠ j) : holes m i ⊆ q ∨ holes m j ⊆ q := by
  by_contra! bad
  obtain ⟨y,a⟩ := unseen bad.1
  obtain ⟨z,b⟩ := unseen bad.2
  apply d
  apply ok i j _ _ (single he _ z) (single he _ y)
  intro x hx
  simp only [mem_erase,a x hx,b x hx,row,mem_sdiff]
  tauto

theorem four {m e : ℕ} (hm : 2 ≤ m) (he : 1 ≤ e) {q : Finset ℕ}
    (ok : separates m e q) : 4 ≤ q.card := by
  have cost (i j : Model) (d : i ≠ j) (a : holes m i ⊆ q) (b : holes m j ⊆ q) :
      4 ≤ q.card := by
    have sep : Disjoint (holes m i) (holes m j) :=
      disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (apart hm d hi)).2 hj
    have le := card_le_card (union_subset a b)
    rwa [card_union_of_disjoint sep,size hm,size hm] at le
  rcases required he ok 0 1 (by decide) with a|b
  · rcases required he ok 1 2 (by decide) with b|c
    · exact cost 0 1 (by decide) a b
    exact cost 0 2 (by decide) a c
  rcases required he ok 0 2 (by decide) with a|c
  · exact cost 0 1 (by decide) a b
  exact cost 1 2 (by decide) b c
end Seven
