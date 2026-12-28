import OneEdge.Fixed

/-!
# Independent orientations on two genuine conflicts

Seven labels suffice at radius two. The optional edge is 5–6.
The second pair interchanges labels 2 and 3. We prove that the two
pairs are disconnected in the full conflict graph on this label type.
-/
namespace OneEdge
open SimpleGraph Finset
open scoped Classical

variable {α : Type} [Fintype α] [DecidableEq α] {R : ℕ}

private theorem no_leaf_hit (hR : 2 ≤ R) (g : World α) (o : α)
    (no : leafBit g = false) : ¬ byDegree o ((problem α R).see g o) true := by
  have h : ∀ v, g.val.degree v ≠ 1 := by simpa [leafBit] using no
  have e : qualifying (fun v => g.val.neighborFinset v) o 1 = ∅ := by
    ext v
    simp [qualifying, h]
  simp [byDegree, problem, localHits g.val _ hR, e]

/-- At a conflict the two local tests have a specific order. The common
reading sees no leaf and exactly one neighbor touching a vertex of degree two. -/
theorem conflict_witness (hR : 2 ≤ R) {g h : World α}
    (e : (problem α R).conflict.Adj g h) :
    ∃ o, (problem α R).see g o = (problem α R).see h o ∧
      ¬ byDegree o ((problem α R).see g o) true ∧ byDegree o ((problem α R).see g o) false := by
  have diff := (bit_iff _).mp (leaf_sufficient α hR) e
  obtain ⟨o, same, disagree⟩ := e
  refine ⟨o, same, ?_⟩
  rw [← leaf_correct hR g o, ← leaf_correct hR h o, ← same] at disagree
  have no : ¬ byDegree o ((problem α R).see g o) true := by
    cases eg : leafBit g
    · exact no_leaf_hit hR g o eg
    · rw [same]
      apply no_leaf_hit hR
      cases eh : leafBit h
      · rfl
      · exact (diff (eg.trans eh.symm)).elim
  refine ⟨no, ?_⟩
  by_contra bad
  apply disagree
  cases leafBit g <;> cases leafBit h <;> simp [no, bad]

namespace Seven
abbrev L := Fin 7

/-- A diamond with a fork on vertex 1. Swap chooses the degree-two end.
Close joins the tips of the fork. -/
def lists (swap close : Bool) (v : L) : Finset L :=
  match v.val with
  | 0 => {1, 2, 3}
  | 1 => if swap then {0, 3, 4} else {0, 2, 4}
  | 2 => if swap then {0, 3} else {0, 1, 3}
  | 3 => if swap then {0, 1, 2} else {0, 2}
  | 4 => {1, 5, 6}
  | 5 => if close then {4, 6} else {4}
  | _ => if close then {4, 5} else {4}

def layer (v : L) : ℕ :=
  match v.val with
  | 0 => 0
  | 1 | 2 | 3 => 1
  | 4 => 2
  | _ => 3

variable (s t : Bool)

def net : SimpleGraph L where
  Adj x y := y ∈ lists s t x
  symm := ⟨by intro x y; decide +revert⟩
  loopless := ⟨by intro x; decide +revert⟩

theorem nbr (v : L) : (net s t).neighborFinset v = lists s t v := by
  ext w
  rw [mem_neighborFinset]
  rfl

theorem downhill (v : L) (h : v ≠ 0) : ∃ w, (net s t).Adj v w ∧ layer w < layer v := by
  change ∃ w, w ∈ lists s t v ∧ layer w < layer v
  decide +revert

theorem conn : (net s t).Connected := by
  have reach : ∀ n v, layer v = n → (net s t).Reachable v 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro v hv
      by_cases h : v = 0
      · subst v; exact .rfl
      obtain ⟨w, e, less⟩ := downhill s t v h
      exact e.reachable.trans (ih _ (hv ▸ less) w rfl)
  exact ⟨fun u v => (reach _ u rfl).trans (reach _ v rfl).symm⟩

theorem bound : (net s t).maxDegree ≤ 3 := by
  apply maxDegree_le_of_forall_degree_le
  intro v
  rw [← card_neighborFinset_eq_degree, nbr]
  decide +revert

def world : World L := ⟨net s t, conn s t, by decide, bound s t⟩

theorem row (v : L) : (net s t).dist 0 v = layer v := by
  apply labelExact (conn s t) 0 layer rfl _ (downhill s t) v
  change ∀ x y, y ∈ lists s t x → layer x ≤ layer y + 1
  decide +revert

theorem shared : (problem L 2).see (world s false) 0 = (problem L 2).see (world s true) 0 := by
  simp only [problem, world, readAt, funext (row s false), funext (row s true),
    nbr, Prod.mk.injEq, true_and]
  funext v
  decide +revert

private theorem flag_true {β : Type} [Fintype β] (g : World β) :
    leafBit g = true ↔ ∃ v, g.val.degree v = 1 := by simp [leafBit]

theorem flag : leafBit (world s t) = !t := by
  apply Bool.eq_iff_iff.mpr
  rw [flag_true]
  change (∃ v, (net s t).degree v = 1) ↔ _
  have eq : (∃ v, (net s t).degree v = 1) ↔ ∃ v, (lists s t v).card = 1 := by
    apply exists_congr
    intro v
    rw [← card_neighborFinset_eq_degree, nbr]
  rw [eq]
  clear eq
  decide +revert

theorem answer : (problem L 2).want (world s t) 0 ↔ t = true := by
  rw [← leaf_correct (by decide) (world s t), flag]
  unfold byDegree
  change (qualifying (readAt (net s t) 0 2).2 0 _).card = 1 ↔ _
  rw [localHits _ _ (by decide), funext (nbr s t)]
  decide +revert

theorem edge : (problem L 2).conflict.Adj (world s false) (world s true) := by
  exact ⟨0, shared s, fun eq => Bool.false_ne_true ((answer s false).mp
    (eq.mpr ((answer s true).mpr rfl)))⟩

/-- Every possible witness of a conflict sees the five non-tip lists. -/
private theorem cover (o : L)
    (no : ¬ (qualifying (lists s t) o 1).card = 1)
    (yes : (qualifying (lists s t) o 2).card = 1)
    (v : L) (a : v ≠ 5) (b : v ≠ 6) :
    o = v ∨ v ∈ lists s t o ∨ ∃ u ∈ lists s t o, v ∈ lists s t u := by
  decide +revert

theorem visible {q : World L} (e : (problem L 2).conflict.Adj (world s t) q)
    (v : L) (a : v ≠ 5) (b : v ≠ 6) :
    q.val.neighborFinset v = lists s t v := by
  obtain ⟨o, same, no, yes⟩ := conflict_witness (by decide) e
  simp only [problem, world, byDegree, localHits _ _ (by decide : 2 ≤ 2),
    funext (nbr s t), Bool.false_eq_true, ↓reduceIte] at no yes
  have near : (net s t).dist o v ≤ 2 := by
    rcases cover s t o no yes v a b with eq | edge | ⟨u, left, right⟩
    · simp [eq]
    · rw [dist_eq_one_iff_adj.mpr (show (net s t).Adj o v from edge)]
      decide
    · have eq := dist_eq_one_iff_adj.mpr (show (net s t).Adj o u from left)
      have := oneStep (show (net s t).Adj u v from right).symm o
      omega
  have dist := congrFun (congrArg Prod.fst same) v
  have data := congrFun (congrArg Prod.snd same) v
  simp only [problem, world, readAt] at dist data
  rw [← dist, ite_eq_left near, ite_eq_left near, nbr] at data
  exact data.symm

private theorem outside (t' : Bool) (v : L) (a : v ≠ 5) (b : v ≠ 6) :
    lists s t v = lists s t' v := by decide +revert

/-- In the full class of graphs on these labels, an adjacent world must be
the same diamond and fork with some choice of the tip edge. -/
theorem stays {q : World L} (e : (problem L 2).conflict.Adj (world s t) q) :
    ∃ u, q = world s u := by
  let u := decide (q.val.Adj 5 6)
  have eq (x y : L) (a : x ≠ 5) (b : x ≠ 6) : q.val.Adj x y ↔ (net s u).Adj x y := by
    rw [← mem_neighborFinset, visible s t e x a b, outside s t u x a b]
    rfl
  have tips : q.val.Adj 5 6 ↔ (net s u).Adj 5 6 := by
    have aux (r : Bool) : 6 ∈ lists s r 5 ↔ r = true := by
      cases s <;> cases r <;> decide
    change q.val.Adj 5 6 ↔ 6 ∈ lists s u 5
    rw [aux]
    exact decide_eq_true_iff.symm
  refine ⟨u, Subtype.ext (SimpleGraph.ext ?_)⟩
  funext x y
  apply propext
  change q.val.Adj x y ↔ (net s u).Adj x y
  by_cases hx : x = 5 ∨ x = 6
  · by_cases hy : y = 5 ∨ y = 6
    · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · simp
      · exact tips
      · rw [adj_comm, adj_comm (G := net s u)]
        exact tips
      · simp
    · rw [adj_comm, adj_comm (G := net s u)]
      exact eq y x (fun h => hy (.inl h)) (fun h => hy (.inr h))
  · exact eq x y (fun h => hx (.inl h)) (fun h => hx (.inr h))

/-- The entire connected component consists of exactly this pair. -/
theorem pair_component (q : World L) :
    (problem L 2).conflict.Reachable (world s false) q ↔ ∃ u, q = world s u := by
  constructor
  · rintro ⟨p⟩
    suffices ∀ x y, (problem L 2).conflict.Walk x y → (∃ u, x = world s u) →
        ∃ u, y = world s u from this _ _ p ⟨false, rfl⟩
    intro x y path
    induction path with
    | nil => exact id
    | cons e _ ih =>
      rintro ⟨u, rfl⟩
      exact ih (stays s u e)
  · rintro ⟨u, rfl⟩
    cases u
    · exact .rfl
    · exact (edge s).reachable

theorem apart :
    ¬ (problem L 2).conflict.Reachable (world false false) (world true false) := by
  intro p
  obtain ⟨u, eq⟩ := (pair_component false _).mp p
  have h := congrArg (fun g : World L => g.val.Adj 1 2) eq
  change (2 ∈ lists true false 1) = (2 ∈ lists false u 1) at h
  have no : 2 ∉ lists true false 1 := by decide
  have yes : 2 ∈ lists false u 1 := by cases u <;> decide
  exact no (h.symm ▸ yes)

/-- All four orientations occur even after ignoring the isolated graphs. -/
theorem independent_pairs (a b : Bool) :
    ∃ code : World L → Bool, (problem L 2).Sufficient code ∧
      code (world false false) = a ∧ code (world false true) = (!a) ∧
      code (world true false) = b ∧ code (world true true) = (!b) := by
  obtain ⟨code, ok, left, right⟩ := free_bits (by decide) apart a b
  have opp (z : Bool) : code (world z true) = !(code (world z false)) := by
    have diff := (bit_iff code).mp ok (edge z)
    exact (show ∀ x y : Bool, x ≠ y → y = (!x) by decide) _ _ diff
  exact ⟨code, ok, left, by rw [opp, left], right, by rw [opp, right]⟩

/-- One sufficient bit realizes every combination with leaf status on
graphs incident to conflicts. Neither bit determines the other in isolation. -/
theorem all_four :
    ∃ code : World L → Bool, (problem L 2).Sufficient code ∧
      ∀ a b : Bool, ∃ g h, (problem L 2).conflict.Adj g h ∧ leafBit g = a ∧ code g = b := by
  obtain ⟨code, ok, ff, ft, tf, tt⟩ := independent_pairs false true
  refine ⟨code, ok, ?_⟩
  intro a b
  cases a <;> cases b
  · exact ⟨_, _, (edge true).symm, flag true true, tt⟩
  · exact ⟨_, _, (edge false).symm, flag false true, ft⟩
  · exact ⟨_, _, edge false, flag false false, ff⟩
  · exact ⟨_, _, edge true, flag true false, tf⟩

end Seven

/-- On a single ambiguous reading, the orientation *is* fixed.
All worlds sharing that reading lie in the same conflict component. -/
theorem ambiguous_view (hR : 2 ≤ R) {code : World α → Bool}
    (ok : (problem α R).Sufficient code) (o : α) (d : Reading α)
    (pos : ∃ x, (problem α R).see x o = d ∧ (problem α R).want x o)
    (neg : ∃ y, (problem α R).see y o = d ∧ ¬ (problem α R).want y o) :
    ∃! flip : Bool, ∀ g, (problem α R).see g o = d → code g = (leafBit g ^^ flip) := by
  obtain ⟨x, dx, yes⟩ := pos
  obtain ⟨y, dy, no⟩ := neg
  have e : (problem α R).conflict.Adj x y :=
    ⟨o, dx.trans dy.symm, fun h => no (h.mp yes)⟩
  obtain ⟨m, orient, _⟩ := (all_bits hR code).mp ok
  refine ⟨m ((problem α R).conflict.connectedComponentMk x), ?_, ?_⟩
  · intro g dg
    have reach : (problem α R).conflict.Reachable g x := by
      by_cases h : (problem α R).want g o
      · have gy : (problem α R).conflict.Adj g y :=
          ⟨o, dg.trans dy.symm, fun eq => no (eq.mp h)⟩
        exact gy.reachable.trans e.symm.reachable
      · have gx : (problem α R).conflict.Adj g x :=
          ⟨o, dg.trans dx.symm, fun eq => h (eq.mpr yes)⟩
        exact gx.reachable
    rw [orient g, ConnectedComponent.sound reach]
  · intro b hb
    have cancel : ∀ a i j : Bool, (a ^^ i) = (a ^^ j) → i = j := by decide
    exact cancel _ _ _ ((hb x dx).symm.trans (orient x))

end OneEdge
