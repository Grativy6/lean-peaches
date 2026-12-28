import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# When one edge is invisible to a distance row

The endpoint test uses distances *after* deletion. In a connected graph
these are ordinary shortest-path lengths, with vertices kept labelled.
-/
namespace OneEdge
open SimpleGraph
variable {α : Type*} {G H : SimpleGraph α}

theorem oneStep {v w : α} (e : G.Adj v w) (o : α) :
    G.dist o v ≤ G.dist o w + 1 := by
  have := e.symm.diff_dist_adj (u := o)
  omega

/-- A labelling that starts at zero and increases by at most one per edge
is a lower bound on shortest-path lengths. -/
theorem labelLower (conn : G.Connected) (o : α) (f : α → ℕ) (h₀ : f o = 0)
    (step : ∀ v w, G.Adj v w → f v ≤ f w + 1) (v : α) : f v ≤ G.dist o v := by
  have aux {u w : α} (p : G.Walk u w) : f u ≤ f w + p.length := by
    induction p with
    | nil => simp
    | @cons u x w e p ih =>
      have := step u x e
      rw [Walk.length_cons]
      omega
  obtain ⟨p,hp⟩ := conn.exists_walk_length_eq_dist v o
  simpa only [h₀, zero_add, hp, dist_comm (u := v) (v := o)] using aux p

/-- A descending neighbour at every other vertex makes the lower bound exact. -/
theorem labelExact (conn : G.Connected) (o : α) (f : α → ℕ) (h₀ : f o = 0)
    (step : ∀ v w, G.Adj v w → f v ≤ f w + 1)
    (downhill : ∀ v, v ≠ o → ∃ w, G.Adj v w ∧ f w < f v)
    (v : α) : G.dist o v = f v := by
  apply Nat.le_antisymm _ (labelLower conn o f h₀ step v)
  suffices ∀ n w, f w = n → G.dist o w ≤ n from this _ _ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hw
    by_cases he : w = o
    · simp [he]
    obtain ⟨x,e,hx⟩ := downhill w he
    have := ih (f x) (by omega) x rfl
    have := oneStep e o
    omega

/-- A row survives deletion iff the two endpoint distances in the smaller
graph differ by at most one. This includes endpoints in consecutive layers. -/
theorem rowIff {a b : α} (edge : H.Adj a b)
    (cut : G = H.deleteEdges {s(a,b)}) (conn : G.Connected) (o : α) :
    (∀ v, H.dist o v = G.dist o v) ↔
    G.dist o a ≤ G.dist o b + 1 ∧ G.dist o b ≤ G.dist o a + 1 := by
  have sub : G ≤ H := cut ▸ deleteEdges_le _
  constructor
  · intro same
    rw [← same a, ← same b]
    exact ⟨oneStep edge o, oneStep edge.symm o⟩
  · intro bounds v
    apply Nat.le_antisymm ((conn o v).dist_anti sub)
    refine labelLower (conn.mono sub) o (G.dist o) dist_self ?_ v
    intro u w e
    by_cases he : s(u,w) = s(a,b)
    · rw [Sym2.eq_iff] at he
      rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact bounds.1
      · exact bounds.2
    · have e' : G.Adj u w := by
        rw [cut,deleteEdges_adj,Set.mem_singleton_iff]
        exact ⟨e,he⟩
      exact oneStep e' o
end OneEdge
