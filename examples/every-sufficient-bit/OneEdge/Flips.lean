import OneEdge.Result

/-! Count membership changes, including those away from the endpoints. -/
namespace OneEdge
open SimpleGraph Finset Kind Spacer
variable {r : ℕ}

noncomputable def changes (r : ℕ) : Finset (V r) :=
  univ.filter fun v => ¬ (v ∈ X (graph r true) ↔ v ∈ X (graph r false))

noncomputable def unchangedNeighbors (r : ℕ) : Finset (V r) :=
  (changes r).filter fun v =>
    (graph r true).neighborFinset v = (graph r false).neighborFinset v

theorem spacer_out (hr : 1 ≤ r) (j : Spacer) : z j ∉ X (graph r true) := by
  simpa [bit] using spacer_zero hr j

theorem last_out (hr : 1 ≤ r) : c (last r) S ∉ X (graph r true) := by
  intro hv
  have eq := cell hr (last r)
  rw [blockCount hr] at eq
  simp [bit, hv] at eq
  omega

theorem disjointX (hr : 1 ≤ r) : Disjoint (X (graph r true)) (X (graph r false)) := by
  rw [Finset.disjoint_left, openX]
  intro v hv h'
  simp only [mem_insert, mem_singleton] at h'
  rcases h' with rfl | rfl
  all_goals exact spacer_out hr _ hv

theorem allChanges (hr : 1 ≤ r) : changes r = insert (z z3) (insert (z z1) (X (graph r true))) := by
  ext v
  have hd : v ∈ X (graph r true) → v ∉ X (graph r false) :=
    fun hv => Finset.disjoint_left.mp (disjointX hr) hv
  simp only [changes, mem_filter, mem_univ, true_and, openX, mem_insert, mem_singleton] at hd ⊢
  tauto

theorem sameNeighbors (v : V r) (h₃ : v ≠ z z3) (hs : v ≠ c (last r) S) :
    (graph r true).neighborFinset v = (graph r false).neighborFinset v := by
  ext w
  rw [mem_neighborFinset, mem_neighborFinset, cut, deleteEdges_adj, Set.mem_singleton_iff,
    Sym2.eq_iff]
  grind

theorem z3_changes (r : ℕ) :
    (graph r true).neighborFinset (z z3) ≠ (graph r false).neighborFinset (z z3) := by
  intro eq
  have he : c (last r) S ∈ (graph r true).neighborFinset (z z3) := by
    rw [mem_neighborFinset]
    exact link r
  rw [eq, mem_neighborFinset, adj] at he
  simp [z, c, nbr] at he

theorem away (hr : 1 ≤ r) :
    unchangedNeighbors r = insert (z z1) (X (graph r true)) := by
  ext v
  rw [unchangedNeighbors, allChanges hr, mem_filter, mem_insert]
  constructor
  · rintro ⟨hv | hv, he⟩
    · subst v
      exact (z3_changes r he).elim
    · exact hv
  · intro hv
    refine ⟨Or.inr hv, sameNeighbors v ?_ ?_⟩
    · rintro rfl
      exact (show z z3 ∉ insert (z z1) (X (graph r true)) by
        simp only [mem_insert]; exact fun h' => h'.elim (by simp [z]) (spacer_out hr z3)) hv
    · rintro rfl
      exact (show c (last r) S ∉ insert (z z1) (X (graph r true)) by
        simp only [mem_insert]; exact fun h' => h'.elim (by simp [z,c]) (last_out hr)) hv

/-- In the 163-vertex example the net decrease is 76, but 80 labels flip.
Exactly 79 of those vertices have identical open neighbourhoods across the cut. -/
theorem flipCounts (hr : 1 ≤ r) : (changes r).card = 5*(3*r+1) ∧
    (unchangedNeighbors r).card = 5*(3*r+1)-1 := by
  have hz : z z3 ∉ insert (z z1) (X (graph r true)) := by
    simp only [mem_insert]
    exact fun h' => h'.elim (by simp [z]) (spacer_out hr z3)
  rw [away hr, allChanges hr, card_insert_of_notMem hz, card_insert_of_notMem (spacer_out hr z1),
    closedXCount hr]
  omega

theorem flips163 : (changes 5).card = 80 ∧ (unchangedNeighbors 5).card = 79 :=
  flipCounts (r := 5) (by decide)

end OneEdge
