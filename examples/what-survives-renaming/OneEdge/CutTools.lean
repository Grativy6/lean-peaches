import OneEdge.Relabel

/-! A conflict is a pair of worlds with a common reading and different answers.
We work at radius two throughout. -/
namespace OneEdge.Cut
open SimpleGraph Finset
open scoped Classical

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

abbrev Clash (g h : World α) := (problem α 2).conflict.Adj g h
def Active (g : World α) := ∃ h, Clash g h

/-- Every joint choice of colors on the two active worlds extends to an
isomorphism-invariant correct bit on the entire graph class. -/
def Freedom (α : Type) [Fintype α] [DecidableEq α] : Prop :=
  ∃ g h : World α, Active g ∧ Active h ∧
    ∀ a b : Bool, ∃ f : World α → Bool, Valid 2 f ∧ f g = a ∧ f h = b

def Pass (g : World α) (o : α) (d : ℕ) :=
  ∃! w, g.val.Adj o w ∧ ∃ u, g.val.Adj w u ∧ g.val.degree u = d

omit [DecidableEq α] in
theorem pass_iff (g : World α) (o : α) (d : ℕ) :
    Pass g o d ↔ (qualifying (fun v => g.val.neighborFinset v) o d).card = 1 := by
  rw [Finset.card_eq_one]
  simp only [Pass, ExistsUnique, Finset.ext_iff, qualifying, mem_filter,
    mem_singleton, mem_neighborFinset, card_neighborFinset_eq_degree]
  constructor
  · rintro ⟨w,⟨a,b⟩,u⟩
    exact ⟨w,fun x => ⟨u x,fun eq => eq.symm ▸ (show g.val.Adj o w ∧ (∃ u, g.val.Adj w u ∧ g.val.degree u = d) from ⟨a,b⟩)⟩⟩
  · rintro ⟨w,eq⟩
    exact ⟨w,(eq w).mpr rfl,fun y => (eq y).mp⟩

theorem pass_answer (g : World α) (o : α) :
    (problem α 2).want g o ↔ Pass g o (if leafBit g then 1 else 2) := by
  rw [← leaf_correct (by decide), pass_iff]
  simp only [problem, byDegree, localHits _ _ (by decide : 2 ≤ 2)]

omit [DecidableEq α] in
theorem plain (g : World α) : leafBit g = false ↔ ∀ v, g.val.degree v ≠ 1 := by
  simp [leafBit]

omit [DecidableEq α] in
theorem two (g : World α) (h : leafBit g = false) (v : α) : 2 ≤ g.val.degree v := by
  have hn := g.property.2.1
  let _ : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have := g.property.1.preconnected.minDegree_pos_of_nontrivial
  have := g.val.minDegree_le_degree v
  have := (plain g).mp h v
  omega

omit [DecidableEq α] in
theorem three (g : World α) (v : α) : g.val.degree v ≤ 3 :=
  (g.val.degree_le_maxDegree v).trans g.property.2.2

omit [DecidableEq α] in
theorem no_one (g : World α) (h : leafBit g = false) (v : α) : ¬ Pass g v 1 := by
  rintro ⟨_, ⟨_, u, _, hu⟩, _⟩
  exact (plain g).mp h u hu

omit [DecidableEq α] in
theorem focus_three {g : World α} {o : α} (hit : Pass g o 2) (lo : 2 ≤ g.val.degree o) :
    g.val.degree o = 3 := by
  have hi := three g o
  by_contra ne
  have eq : g.val.degree o = 2 := by omega
  obtain ⟨w, _, unique⟩ := hit
  have h : 1 < (g.val.neighborFinset o).card := by simp [eq]
  obtain ⟨x,hx,diff⟩ := Finset.exists_mem_ne h w
  rw [mem_neighborFinset] at hx
  exact diff (unique x ⟨hx,o,hx.symm,eq⟩)

structure Same (g h : World α) (o : α) : Prop where
  row : ∀ v, g.val.dist o v = h.val.dist o v
  localAdj : ∀ v, g.val.dist o v ≤ 2 → ∀ u, (g.val.Adj v u ↔ h.val.Adj v u)

theorem same_iff (g h : World α) (o : α) :
    (problem α 2).see g o = (problem α 2).see h o ↔ Same g h o := by
  simp only [problem, readAt, Prod.mk.injEq, funext_iff]
  constructor
  · rintro ⟨row, data⟩
    refine ⟨row, fun v hv u => ?_⟩
    have eq := data v
    rw [← row v, ite_eq_left hv, ite_eq_left hv] at eq
    rw [← mem_neighborFinset, ← mem_neighborFinset, eq]
  · intro s
    refine ⟨s.row, fun v => ?_⟩
    rw [← s.row v]
    split
    · ext u
      rw [mem_neighborFinset,mem_neighborFinset]
      exact s.localAdj v (by assumption) u
    · rfl

omit [DecidableEq α] in
theorem Same.symm {g h : World α} {o : α} (s : Same g h o) : Same h g o :=
  ⟨fun v => (s.row v).symm, fun v hv u => (s.localAdj v (by rw [s.row]; exact hv) u).symm⟩

omit [DecidableEq α] in
theorem Same.pass {g h : World α} {o : α} (s : Same g h o) (d : ℕ) :
    Pass g o d ↔ Pass h o d := by
  rw [pass_iff, pass_iff, ← localHits g.val o (by decide : 2 ≤ 2),
    ← localHits h.val o (by decide : 2 ≤ 2)]
  have eq := (same_iff _ _ _).mpr s
  change readAt g.val o 2 = readAt h.val o 2 at eq
  rw [eq]

theorem opposite {g h : World α} (e : Clash g h) : leafBit g ≠ leafBit h :=
  (bit_iff _).mp (leaf_sufficient α (by decide : 2 ≤ 2)) e

theorem witness {g h : World α} (e : Clash g h) :
    ∃ o, Same g h o ∧ Pass g o 2 ∧ g.val.degree o = 3 ∧
      ∀ v, g.val.dist o v ≤ 2 → 2 ≤ g.val.degree v := by
  obtain ⟨o,eq,_,yes⟩ := conflict_witness (by decide) e
  have s := (same_iff _ _ _).mp eq
  have lo (v) (hv : g.val.dist o v ≤ 2) : 2 ≤ g.val.degree v := by
    cases q : leafBit g
    · exact two g q v
    · have no : leafBit h = false := by
        cases r : leafBit h
        · rfl
        · exact (opposite e (q.trans r.symm)).elim
      have adj : g.val.neighborFinset v = h.val.neighborFinset v := by
        ext u
        rw [mem_neighborFinset,mem_neighborFinset]
        exact s.localAdj v hv u
      rw [← card_neighborFinset_eq_degree, adj, card_neighborFinset_eq_degree]
      exact two h no v
  have hit : Pass g o 2 := by
    rw [pass_iff]
    simpa only [byDegree,problem,localHits _ _ (by decide : 2 ≤ 2),Bool.false_eq_true,
      ↓reduceIte] using yes
  exact ⟨o,s,hit,focus_three hit (lo o (by simp)),lo⟩

theorem clash_of {g h : World α} {o : α} (s : Same g h o) (hit : Pass g o 2)
    (no : leafBit g = false) (yes : leafBit h = true) : Clash g h := by
  refine ⟨o,(same_iff _ _ _).mpr s,?_⟩
  rw [pass_answer, pass_answer, no, yes, ← s.pass]
  exact fun eq => no_one g no o (eq.mp hit)

omit [DecidableEq α] in
theorem down {g : World α} {o v : α} (pos : 0 < g.val.dist o v) :
    ∃ w, g.val.Adj v w ∧ g.val.dist o v = g.val.dist o w + 1 := by
  obtain ⟨p,hp⟩ := g.property.1.exists_walk_length_eq_dist v o
  rw [dist_comm] at hp
  generalize hu : o = u at p hp
  subst u
  cases p with
  | nil => simp at pos
  | @cons _ w _ adj tail =>
    have lo := dist_le tail
    rw [dist_comm] at lo
    rw [Walk.length_cons] at hp
    have up := oneStep adj o
    exact ⟨w,adj,by omega⟩

theorem labelConnected {V : Type} (G : SimpleGraph V) (o : V) (f : V → ℕ)
    (steps : ∀ v, v ≠ o → ∃ w, G.Adj v w ∧ f w < f v) : G.Connected := by
  have reach : ∀ n v, f v = n → G.Reachable v o := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v hv
      by_cases h : v = o
      · subst v; exact .rfl
      obtain ⟨w, e, less⟩ := steps v h
      exact e.reachable.trans (ih _ (hv ▸ less) w rfl)
  let _ : Nonempty V := ⟨o⟩
  exact ⟨fun u v => (reach _ u rfl).trans (reach _ v rfl).symm⟩

end OneEdge.Cut
