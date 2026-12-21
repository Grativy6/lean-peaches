import OneEdge.Seven

/-!
# Relabeling-invariant broadcasts
The encoder is constant under graph isomorphisms. A conflict reverses
the bit, whereas renaming vertices preserves it. After XOR with the
leaf flag, both moves preserve the resulting orientation.
-/
namespace OneEdge
open SimpleGraph
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {R : ℕ}

def Invariant (b : World α → Bool) : Prop :=
  ∀ {g h : World α}, (g.val ≃g h.val) → b g = b h

omit [DecidableEq α] in
theorem leaf_invariant (α : Type) [Fintype α] :
    Invariant (leafBit (α := α)) := by
  intro g h e
  apply Bool.eq_iff_iff.mpr
  simp only [leafBit, decide_eq_true_eq]
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨e v, (e.degree_eq v).trans hv⟩
  · rintro ⟨v, hv⟩
    exact ⟨e.symm v, (e.symm.degree_eq v).trans hv⟩

/-- Quot identifies graphs along either kind of step, including arbitrary chains. -/
def Step (R : ℕ) (g h : World α) : Prop :=
  Nonempty (g.val ≃g h.val) ∨ (problem α R).conflict.Adj g h

abbrev Block (α : Type) [Fintype α] [DecidableEq α] (R : ℕ) :=
  Quot (Step (α := α) R)

def block (R : ℕ) (g : World α) : Block α R := Quot.mk _ g

def Valid (R : ℕ) (b : World α → Bool) : Prop :=
  (problem α R).Sufficient b ∧ Invariant b

theorem constant_mask (hR : 2 ≤ R) {b : World α → Bool} (hb : Valid R b)
    {g h : World α} (step : Step R g h) :
    (leafBit g ^^ b g) = (leafBit h ^^ b h) := by
  rcases step with ⟨⟨e⟩⟩ | edge
  · rw [leaf_invariant α e, hb.2 e]
  · obtain ⟨m, eq, _⟩ := (all_bits hR b).mp hb.1
    have cancel : ∀ x y : Bool, (x ^^ (x ^^ y)) = y := by decide
    rw [eq g, eq h, cancel, cancel, ConnectedComponent.sound edge.reachable]

noncomputable def paintBlock (m : Block α R → Bool) (g : World α) : Bool :=
  leafBit g ^^ m (block R g)

theorem valid_paint (hR : 2 ≤ R) (m : Block α R → Bool) :
    Valid R (paintBlock m) := by
  constructor
  · apply (bit_iff _).mpr
    intro g h edge
    have eq : block R g = block R h := Quot.sound (show Step R g h from .inr edge)
    have diff := (bit_iff _).mp (leaf_sufficient α hR) edge
    unfold paintBlock
    rw [eq]
    exact (show ∀ x y z : Bool, x ≠ y → (x ^^ z) ≠ (y ^^ z) by decide) _ _ _ diff
  · intro g h e
    have eq : block R g = block R h := Quot.sound (show Step R g h from .inl ⟨e⟩)
    unfold paintBlock
    rw [eq, leaf_invariant α e]

/-- Every block independently chooses the orientation of the leaf flag. -/
noncomputable def invariantEquiv (α : Type) [Fintype α] [DecidableEq α] (hR : 2 ≤ R) :
    (Block α R → Bool) ≃ {b : World α → Bool // Valid R b} where
  toFun m := ⟨paintBlock m, valid_paint hR m⟩
  invFun b := Quot.lift (fun g => leafBit g ^^ b.val g)
    (fun _ _ e => constant_mask hR b.property e)
  left_inv m := by
    funext q
    induction q using Quot.ind with
    | _ g =>
      exact (show ∀ x y : Bool, (x ^^ (x ^^ y)) = y by decide) (leafBit g) (m (block R g))
  right_inv b := by
    apply Subtype.ext
    funext g
    exact (show ∀ x y : Bool, (x ^^ (x ^^ y)) = y by decide) (leafBit g) (b.val g)

/-- The exponent is the number of components after merging isomorphic worlds. -/
theorem invariant_count (α : Type) [Fintype α] [DecidableEq α] (hR : 2 ≤ R) :
    Nat.card {b : World α → Bool // Valid R b} = 2 ^ Nat.card (Block α R) := by
  rw [Nat.card_congr (invariantEquiv α hR).symm, Nat.card_fun, Nat.card_eq_fintype_card,
    Fintype.card_bool]

namespace Seven
def rename (t : Bool) : net false t ≃g net true t where
  toEquiv := Equiv.swap 2 3
  map_rel_iff' := by
    intro x y
    change (Equiv.swap (2 : L) 3 y ∈ lists true t (Equiv.swap (2 : L) 3 x)) ↔
      y ∈ lists false t x
    decide +revert

/-- The two pairs from the workshop must have the same orientation. -/
theorem tied {b : World L → Bool} (ok : Valid 2 b) :
    ∃ a : Bool, ∀ s : Bool, b (world s false) = a ∧ b (world s true) = (!a) := by
  have eq (t : Bool) : b (world false t) = b (world true t) :=
    ok.2 (g := world false t) (h := world true t) (rename t)
  have diff := (bit_iff b).mp ok.1 (edge false)
  have op := (show ∀ x y : Bool, x ≠ y → y = (!x) by decide) _ _ diff
  refine ⟨b (world false false), ?_⟩
  intro s
  cases s
  · exact ⟨rfl, op⟩
  · exact ⟨(eq false).symm, (eq true).symm.trans op⟩

end Seven
end OneEdge

/-- info: 'OneEdge.leaf_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.leaf_invariant

/-- info: 'OneEdge.constant_mask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.constant_mask

/-- info: 'OneEdge.valid_paint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.valid_paint

/-- info: 'OneEdge.invariantEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.invariantEquiv

/-- info: 'OneEdge.invariant_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.invariant_count

/-- info: 'OneEdge.Seven.rename' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Seven.rename

/-- info: 'OneEdge.Seven.tied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Seven.tied
