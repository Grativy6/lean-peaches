import OneEdge.Graph

/-! Connectedness, degrees, and the literal deletion of a single edge. -/
namespace OneEdge
open SimpleGraph Finset Kind Spacer
variable {r : ℕ}

theorem link (r : ℕ) : (graph r true).Adj (z z3) (c (last r) S) := by
  simp [adj, nbr, z]

theorem cut (r : ℕ) : graph r false =
    (graph r true).deleteEdges {s(z z3, c (last r) S)} := by
  ext u v
  rw [deleteEdges_adj, adj, adj, Set.mem_singleton_iff, Sym2.eq_iff]
  rcases u with (_|_|_) | ⟨i,k⟩
  all_goals try cases k
  all_goals simp [nbr, z, c, left, right, last, Fin.ext_iff, -Fin.val_eq_zero_iff]
  all_goals try split_ifs
  all_goals grind

theorem min_deg (r : ℕ) (on : Bool) :
    (graph r on).minDegree = if on then 2 else 1 := by
  apply Nat.le_antisymm
  · have hz := (graph r on).minDegree_le_degree (z z3)
    rw [deg] at hz
    cases on <;> simpa [nbr, z] using hz
  · let _ : Nonempty (V r) := ⟨z z1⟩
    apply le_minDegree_of_forall_le_degree
    intro v
    rw [deg]
    rcases v with (_|_|_) | ⟨i,k⟩
    all_goals try cases k
    all_goals cases on <;> simp [nbr]
    all_goals split <;> simp

theorem max_deg (r : ℕ) (on : Bool) : (graph r on).maxDegree = 3 := by
  apply Nat.le_antisymm
  · apply maxDegree_le_of_forall_degree_le
    intro v; rw [deg]
    rcases v with (_|_|_) | ⟨i,k⟩
    all_goals try cases k
    all_goals simp [nbr]
    all_goals split <;> simp
  · have hz := (graph r on).degree_le_maxDegree (c 0 h)
    rw [deg] at hz
    exact hz

theorem leaf (v : V r) : (graph r false).degree v = 1 ↔ v = z z3 := by
  rw [deg]
  rcases v with (_|_|_) | ⟨i,k⟩
  all_goals try cases k
  all_goals simp [nbr, z]
  all_goals split <;> simp

theorem along (on : Bool) (i : I r) : (graph r on).Reachable (z z1) (c i S) := by
  have step : (graph r on).Adj (c i S) (left i) := by
    rw [adj]; simp only [c, nbr]; split <;> simp
  induction i using Fin.induction with
  | zero =>
    have hz : left (0 : I r) = z z1 := by simp [left]
    rw [hz] at step
    exact step.symm.reachable
  | succ i ih =>
    have hs : (graph r on).Adj (c i.castSucc S) (left i.castSucc) := by
      rw [adj]; simp only [c, nbr]; split <;> simp
    have he : left (r := r) i.succ = c i.castSucc S := by
      simp [left, down, Fin.ext_iff, -Fin.val_eq_zero_iff]
    rw [he] at step
    exact (ih hs).trans step.symm.reachable

theorem fromStart (on : Bool) (v : V r) : (graph r on).Reachable (z z1) v := by
  have extend {p q : V r} (hp : (graph r on).Reachable (z z1) p)
      (e : q ∈ nbr on p) := hp.trans ((adj on p q).mpr e).reachable
  rcases v with u | ⟨i,k⟩
  · have two := extend (q := z z2) (Reachable.refl (z z1)) (by simp [z, nbr])
    cases u
    · exact Reachable.refl _
    · exact two
    · exact extend two (by simp [z, nbr])
  · have site := along on i
    have port := extend (q := c i h) site (by simp only [c, nbr]; split <;> simp)
    have xx := extend (q := c i x) port (by simp [c, nbr])
    have yy := extend (q := c i y) port (by simp [c, nbr])
    have aa := extend (q := c i a) xx (by simp [c, nbr])
    have bb := extend (q := c i b) yy (by simp [c, nbr])
    cases k
    · exact site
    · exact aa
    · exact bb
    · exact xx
    · exact port
    · exact yy
    · exact extend bb (by simp [c, nbr])
    · exact extend bb (by simp [c, nbr])
    · exact extend aa (by simp [c, nbr])
    · exact extend aa (by simp [c, nbr])

theorem connected (r : ℕ) (on : Bool) : (graph r on).Connected := by
  let _ : Nonempty (V r) := ⟨z z1⟩
  exact ⟨fun u v => (fromStart on u).symm.trans (fromStart on v)⟩

end OneEdge
