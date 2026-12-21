import OneEdge.Colors
import OneEdge.Cost

/-!
# Every sufficient bit in One Edge, One Bit

The worlds are the very graphs quantified over by Fits. No quotient by
relabeling is taken. Each radius and finite label type has a separate task.
-/

namespace OneEdge
open SimpleGraph
open scoped Classical

/-- One vertex of the conflict graph. -/
abbrev World (α : Type) [Fintype α] :=
  {G : SimpleGraph α // G.Connected ∧ 2 < Fintype.card α ∧ G.maxDegree ≤ 3}

noncomputable def problem (α : Type) [Fintype α] [DecidableEq α] (R : ℕ) :
    Task (World α) α (Reading α) where
  see g o := readAt g.val o R
  want g o := o ∈ X g.val

variable {α : Type} [Fintype α] [DecidableEq α] {R : ℕ}

/-- Turn the per-graph existential in Fits into a single graph encoder.
The reverse direction also handles any decision procedure for adjacency. -/
theorem fits_iff_encoder (α : Type) [Fintype α] [DecidableEq α] (R b : ℕ) :
    Fits α R b ↔ ∃ code : World α → Bits b, (problem α R).Sufficient code := by
  constructor
  · rintro ⟨decode, ok⟩
    have per (g : World α) : ∃ m : Bits b, ∀ o,
        decode o ((problem α R).see g o) m ↔ (problem α R).want g o :=
      ok g.val g.property.1 g.property.2.1 g.property.2.2
    choose code correct using per
    exact ⟨code, decode, correct⟩
  · rintro ⟨code, decode, ok⟩
    refine ⟨decode, ?_⟩
    intro G inst conn hn hmax
    have eq : inst = Classical.decRel G.Adj := Subsingleton.elim _ _
    subst inst
    let g : World α := ⟨G, conn, hn, hmax⟩
    exact ⟨code g, ok g⟩

/-- The exact fixed-length criterion at any radius, including zero bits. -/
theorem fits_iff_colorable (α : Type) [Fintype α] [DecidableEq α] (R b : ℕ) :
    Fits α R b ↔ (problem α R).conflict.Colorable (2 ^ b) := by
  rw [fits_iff_encoder, Task.exists_iff_coloring]
  have sz : Fintype.card (Bits b) = 2 ^ b := by simp [Bits]
  exact ((problem α R).conflict.recolorOfEquiv (Fintype.equivFinOfCardEq sz)).nonempty_congr

theorem fits_iff_chromatic (α : Type) [Fintype α] [DecidableEq α] (R b : ℕ) :
    Fits α R b ↔ (problem α R).conflict.chromaticNumber ≤ (↑(2 ^ b : ℕ) : ℕ∞) := by
  rw [chromaticNumber_le_iff_colorable, fits_iff_colorable]

theorem fits_zero_iff (α : Type) [Fintype α] [DecidableEq α] (R : ℕ) :
    Fits α R 0 ↔ (problem α R).conflict = ⊥ := by
  rw [fits_iff_colorable, pow_zero, colorable_one_iff]

theorem fits_one_iff (α : Type) [Fintype α] [DecidableEq α] (R : ℕ) :
    Fits α R 1 ↔ (problem α R).conflict.Colorable 2 := by
  rw [fits_iff_colorable, pow_one]

theorem bit_iff (b : World α → Bool) :
    (problem α R).Sufficient b ↔
      ∀ ⦃g h : World α⦄, (problem α R).conflict.Adj g h → b g ≠ b h :=
  (problem α R).sufficient_iff_proper b

/-- Boolean form of the published encoder and decoder. -/
noncomputable def leafBit (g : World α) : Bool := decide (∃ v, g.val.degree v = 1)

def byDegree (o : α) (data : Reading α) (msg : Bool) : Prop :=
  (qualifying data.2 o (if msg then 1 else 2)).card = 1

theorem leaf_correct (hR : 2 ≤ R) (g : World α) (o : α) :
    byDegree o ((problem α R).see g o) (leafBit g) ↔ (problem α R).want g o := by
  obtain ⟨conn, hn, hmax⟩ := g.property
  simp only [byDegree, problem, leafBit, decide_eq_true_eq, ← leafFlag g.val conn hn,
    localHits g.val o hR]
  exact degreeTest g.val conn hn hmax o

theorem leaf_sufficient (α : Type) [Fintype α] [DecidableEq α] (hR : 2 ≤ R) :
    (problem α R).Sufficient leafBit :=
  ⟨byDegree, leaf_correct hR⟩

/-- Every sufficient bit is the leaf flag XOR a unique component mask. -/
theorem all_bits (hR : 2 ≤ R) (b : World α → Bool) :
    (problem α R).Sufficient b ↔
      ∃! m : (problem α R).conflict.ConnectedComponent → Bool,
        ∀ g, b g = (leafBit g ^^ m ((problem α R).conflict.connectedComponentMk g)) := by
  rw [(problem α R).classify (leaf_sufficient α hR)]
  apply existsUnique_congr
  intro m
  exact ⟨fun eq g => congrFun eq.symm g, fun eq => funext fun g => (eq g).symm⟩

theorem count_bits (α : Type) [Fintype α] [DecidableEq α] (hR : 2 ≤ R) :
    Nat.card {b : World α → Bool // (problem α R).Sufficient b} =
      2 ^ Nat.card (problem α R).conflict.ConnectedComponent :=
  (problem α R).count (leaf_sufficient α hR)

/-- Two graphs have forced relative bit values exactly when a conflict walk joins them. -/
theorem forced_bits (hR : 2 ≤ R) (g h : World α) :
    (problem α R).conflict.Reachable g h ↔
      ∀ b : World α → Bool, (problem α R).Sufficient b → (b g ^^ b h) = (leafBit g ^^ leafBit h) :=
  (problem α R).forced_iff (leaf_sufficient α hR) g h

theorem free_bits (hR : 2 ≤ R) {g h : World α}
    (sep : ¬ (problem α R).conflict.Reachable g h) (a b : Bool) :
    ∃ code : World α → Bool, (problem α R).Sufficient code ∧ code g = a ∧ code h = b :=
  (problem α R).independent (leaf_sufficient α hR) sep a b

/-- A 14-label obstruction to extending the two-color guarantee down to radius one. -/
theorem radius_one_obstruction : ¬ (problem (Branch.W 2 0) 1).conflict.Colorable 2 := by
  intro ok
  have := linearLower 2 0 1 ((fits_one_iff _ _).mpr ok)
  omega

end OneEdge
