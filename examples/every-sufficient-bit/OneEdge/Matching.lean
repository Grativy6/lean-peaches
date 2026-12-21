import OneEdge.Graph

/-! Two general certificates for the project's real-valued matching number.
A list of pairs with disjoint injective ends certifies a lower bound.
A vertex cover (also in the ambient type for induced graphs) certifies an upper bound. -/
namespace OneEdge
open SimpleGraph Finset
open scoped Classical

section General
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι]
variable (G : SimpleGraph α) [DecidableRel G.Adj]

omit [DecidableEq α] in
theorem atMost (n : ℕ)
    (bound : ∀ P : G.Subgraph, P.IsMatching → Fintype.card P.edgeSet ≤ n) :
    G.matchingNumber ≤ (n : ℝ) := by
  unfold matchingNumber
  apply csSup_le
  · exact ⟨_, (⊥ : G.Subgraph), (by intro v hv; cases hv), rfl⟩
  · rintro _ ⟨P, hp, rfl⟩
    change (P.edgeSet.toFinset.card : ℝ) ≤ n
    rw [Set.toFinset_card]
    exact Nat.cast_le.mpr (bound P hp)

theorem pairLower (u v : ι → α) (hu : Function.Injective u) (hv : Function.Injective v)
    (sep : ∀ i j, u i ≠ v j) (edge : ∀ i, G.Adj (u i) (v i)) :
    (Fintype.card ι : ℝ) ≤ G.matchingNumber := by
  let P : G.Subgraph := {
    verts := Set.range u ∪ Set.range v
    Adj := fun x y => (∃ i, x = u i ∧ y = v i) ∨ (∃ i, x = v i ∧ y = u i)
    adj_sub := by
      rintro x y (⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩)
      · exact edge i
      · exact (edge i).symm
    edge_vert := by
      rintro x y (⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩)
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨i, rfl⟩
    symm := ⟨by
      rintro x y (⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩)
      · exact Or.inr ⟨i, rfl, rfl⟩
      · exact Or.inl ⟨i, rfl, rfl⟩⟩ }
  have hp : P.IsMatching := by
    rintro w (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · refine ⟨v i, Or.inl ⟨i,rfl,rfl⟩, ?_⟩
      rintro y (⟨j, eq, rfl⟩ | ⟨j, eq, rfl⟩)
      · exact congrArg v (hu eq).symm
      · exact (sep i j eq).elim
    · refine ⟨u i, Or.inr ⟨i,rfl,rfl⟩, ?_⟩
      rintro y (⟨j, eq, rfl⟩ | ⟨j, eq, rfl⟩)
      · exact (sep j i eq.symm).elim
      · exact congrArg u (hv eq).symm
  let f : ι → P.edgeSet := fun i =>
    ⟨s(u i, v i), Subgraph.mem_edgeSet.mpr (Or.inl ⟨i,rfl,rfl⟩)⟩
  have inj : Function.Injective f := by
    intro i j eq
    have he : s(u i, v i) = s(u j, v j) := congrArg Subtype.val eq
    rcases Sym2.eq_iff.mp he with he | he
    · exact hu he.1
    · exact (sep i j he.1).elim
  have first : (Fintype.card ι : ℝ) ≤ (P.edgeSet.toFinset.card : ℝ) := by
    rw [Set.toFinset_card]
    exact Nat.cast_le.mpr (Fintype.card_le_of_injective f inj)
  refine first.trans ?_
  unfold matchingNumber
  refine le_csSup ?_ ⟨P, hp, rfl⟩
  refine ⟨(Fintype.card α : ℝ), ?_⟩
  rintro _ ⟨Q, hq, rfl⟩
  change (Q.edgeSet.toFinset.card : ℝ) ≤ (Fintype.card α : ℝ)
  apply Nat.cast_le.mpr
  have hq' := matching_card_bound G Q hq
  omega

omit [DecidableEq α] in
/-- Map each matched edge to one covering vertex. Distinct edges
cannot land at the same vertex of a matching. -/
theorem coverUpper {β : Type} [DecidableEq β] (f : α → β) (hf : Function.Injective f)
    (C : Finset β) (cov : ∀ u v, G.Adj u v → f u ∈ C ∨ f v ∈ C) :
    G.matchingNumber ≤ (C.card : ℝ) := by
  apply atMost
  intro P hp
  have covered (e : P.edgeSet) : ∃ w, f w ∈ C ∧ w ∈ e.val := by
    rcases e with ⟨e,he⟩
    induction e using Sym2.inductionOn with
    | _ u v =>
      rcases cov u v (P.adj_sub (Subgraph.mem_edgeSet.mp he)) with h | h
      · exact ⟨u,h,by simp⟩
      · exact ⟨v,h,by simp⟩
  choose w hw hmem using covered
  let toC : P.edgeSet → ↥C := fun e => ⟨f (w e), hw e⟩
  have hi : Function.Injective toC := by
    intro e d eq
    have he : w e = w d := hf (congrArg Subtype.val eq)
    have hd : w e ∈ d.val := he.symm ▸ hmem d
    obtain ⟨a, ha⟩ := Sym2.mem_iff_exists.mp (hmem e)
    obtain ⟨b, hb⟩ := Sym2.mem_iff_exists.mp hd
    have ea := e.property
    have eb := d.property
    rw [ha, Subgraph.mem_edgeSet] at ea
    rw [hb, Subgraph.mem_edgeSet] at eb
    exact Subtype.ext (by rw [ha, hb, hp.eq_of_adj_left ea eb])
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective toC hi

end General

open Spacer Kind

inductive Slot | port | ax | byEdge | LR | MT deriving DecidableEq
open Slot
instance : Fintype Slot := ⟨{port, ax, byEdge, LR, MT}, by intro k; cases k <;> simp⟩

def start : Slot → Kind
  | port => S | ax => a | byEdge => b | LR => L | MT => M

def finish : Slot → Kind
  | port => h | ax => x | byEdge => y | LR => R | MT => T

abbrev Index (r : ℕ) := Unit ⊕ (I r × Slot)

def endpoint {r : ℕ} (u : Spacer) (f : Slot → Kind) : Index r → V r
  | .inl _ => z u
  | .inr (i,j) => c i (f j)

theorem endpoint_inj (r : ℕ) (u : Spacer) (f : Slot → Kind) (hf : Function.Injective f) :
    Function.Injective (endpoint (r := r) u f) := by
  rintro (t|⟨i,k⟩) (t'|⟨j,l⟩) he
  all_goals simp [endpoint, c, z, hf.eq_iff] at he ⊢
  exact he

/-- One edge for the two spacers, five per cell, leaving just z₃. -/
theorem whole (r : ℕ) (on : Bool) :
    (graph r on).matchingNumber = ((5*(3*r+1)+1 : ℕ) : ℝ) := by
  apply le_antisymm
  · apply atMost
    intro P hp
    have bd := matching_card_bound (graph r on) P hp
    rw [Set.toFinset_card, order] at bd
    omega
  · have sz : Fintype.card (Index r) = 5*(3*r+1)+1 := by
      have k : Fintype.card Slot = 5 := by decide
      simp [Index, I, Fintype.card_sum, Fintype.card_prod, k]
      omega
    rw [← sz]
    apply pairLower (graph r on) (endpoint z1 start) (endpoint z2 finish)
    · apply endpoint_inj
      intro i j; cases i <;> cases j <;> simp [start]
    · apply endpoint_inj
      intro i j; cases i <;> cases j <;> simp [finish]
    · have hd (k l : Slot) : start k ≠ finish l := by cases k <;> cases l <;> decide
      rintro (t|⟨i,k⟩) (t'|⟨j,l⟩) <;> simp [endpoint, c, z, hd]
    · rintro (t|⟨i,k⟩)
      · simp [endpoint, adj, z, nbr]
      · cases k <;> simp [endpoint, start, finish, adj, c, nbr]
        split <;> simp

end OneEdge
