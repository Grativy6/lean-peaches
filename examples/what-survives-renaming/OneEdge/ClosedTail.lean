import OneEdge.Switches

/-! Once the core lists are fixed, a distance row from the core forces
all tail edges except the edge between the two tips. -/
namespace OneEdge.Cut.Tail
open SimpleGraph Finset
open scoped Classical

variable {k : ℕ} {s b : Bool} {q : World (W k)} {o : C}

theorem core_fixed (same : Same (world k s b) q (c o)) (x : C) (v : W k) :
    q.val.Adj (c x) v ↔ edge s b (c x) v := by
  apply (same.localAdj _ _ v).symm
  change (net k s b).dist (c o) (c x) ≤ 2
  rw [depth]
  exact (show ∀ s o x, cd s o x ≤ 2 by decide) s o x

theorem observed (same : Same (world k s b) q (c o)) (v : W k) :
    q.val.dist (c o) v = level s o v := (same.row v).symm.trans (depth s b o v)

/-- An outside vertex one layer above p i must be adjacent to p i.
A predecessor in the core is excluded by its visible list. -/
theorem forced (same : Same (world k s b) q (c o)) (i : I k) (v : I k ⊕ Bool)
    (d : level s o (Sum.inr v : W k) = cd s o 4 + 2 + i.val) :
    q.val.Adj (p i) (.inr v) := by
  obtain ⟨w,adj,eq⟩ := down (g := q) (o := c o) (v := .inr v) (by
    rw [observed same,d]; omega)
  rw [observed same,observed same,d] at eq
  have hw : w = p i := by
    rcases w with x|j|u
    · have h := (core_fixed same x _).mp adj.symm
      rcases v with y|z
      · simp only [edge] at h
        simp only [level] at d
        omega
      · exact False.elim h
    · simp only [level] at eq
      exact congrArg p (Fin.ext (by omega : j.val = i.val))
    · simp only [level] at eq
      omega
  exact hw ▸ adj.symm

theorem paths (same : Same (world k s b) q (c o)) (i j : I k) :
    q.val.Adj (p i) (p j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  constructor
  · intro e
    have ne : i.val ≠ j.val := fun h => e.ne (congrArg p (Fin.ext h))
    have a := oneStep e (c o)
    have z := oneStep e.symm (c o)
    rw [observed same,observed same] at a z
    simp only [level] at a z
    omega
  · rintro (h|h)
    · exact forced same i (.inl j) (by simp only [level]; omega)
    · exact (forced same j (.inl i) (by simp only [level]; omega)).symm

theorem tips (same : Same (world k s b) q (c o)) (i : I k) (u : Bool) :
    q.val.Adj (p i) (t u) ↔ i.val = k := by
  constructor
  · intro e
    have a := oneStep e.symm (c o)
    rw [observed same,observed same] at a
    simp only [level] at a
    omega
  · intro last
    exact forced same i (.inr u) (by simp only [level]; omega)

theorem closed (k : ℕ) (s : Bool) : ClosedPair (world k s) := by
  intro b q clash
  obtain ⟨o,same⟩ := core_witness s b clash
  let a := decide (q.val.Adj (t false) (t true))
  have rc (x : C) (v : W k) : q.val.Adj (c x) v ↔ (net k s a).Adj (c x) v := by
    rw [core_fixed same]
    rcases v with y|j|z <;> exact Iff.rfl
  have tt : q.val.Adj (t false) (t true) ↔ a = true := decide_eq_true_iff.symm
  refine ⟨a,Subtype.ext (SimpleGraph.ext ?_)⟩
  funext x y
  apply propext
  change q.val.Adj x y ↔ (net k s a).Adj x y
  rcases x with x|i|u
  · exact rc x y
  · rcases y with y|j|v
    · rw [adj_comm,adj_comm (G := net k s a)]; exact rc y _
    · exact paths same i j
    · exact tips same i v
  · rcases y with y|j|v
    · rw [adj_comm,adj_comm (G := net k s a)]; exact rc y _
    · rw [adj_comm,adj_comm (G := net k s a)]; exact tips same j u
    · cases u <;> cases v
      · simp
      · change q.val.Adj (t false) (t true) ↔ a = true ∧ false ≠ true
        simpa only [ne_eq,Bool.false_eq_true,not_false_eq_true,and_true] using tt
      · rw [adj_comm,adj_comm (G := net k s a)]
        change q.val.Adj (t false) (t true) ↔ a = true ∧ false ≠ true
        simpa only [ne_eq,Bool.false_eq_true,not_false_eq_true,and_true] using tt
      · simp

end OneEdge.Cut.Tail
