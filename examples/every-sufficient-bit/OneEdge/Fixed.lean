import OneEdge.AllBits

/-!
# What if the decoder must stay unchanged?

The eligibility of a graph for an independent bit flip can be checked on that
graph alone. The test below is independent of the radius once R ≥ 2.
-/

namespace OneEdge
open SimpleGraph Finset
open scoped Classical

variable {α : Type} [Fintype α] [DecidableEq α] {R : ℕ}

def KeepsDecoder (R : ℕ) (code : World α → Bool) : Prop :=
  ∀ g o, byDegree o ((problem α R).see g o) (code g) ↔ (problem α R).want g o

/-- Both choices of degree give the same yes/no answer at every vertex. -/
def Flexible (g : World α) : Prop :=
  ∀ o, ((qualifying (fun v => g.val.neighborFinset v) o 1).card = 1 ↔
    (qualifying (fun v => g.val.neighborFinset v) o 2).card = 1)

theorem flexible_iff (hR : 2 ≤ R) (g : World α) :
    Flexible g ↔ ∀ o, byDegree o ((problem α R).see g o) true ↔
      byDegree o ((problem α R).see g o) false := by
  simp [Flexible, byDegree, problem, localHits g.val _ hR]

private theorem two_inputs (a b : Bool) (P : Bool → Prop) (hne : a ≠ b)
    (h : P a ↔ P b) : P true ↔ P false := by
  cases a <;> cases b <;> first | exact h | exact h.symm | exact (hne rfl).elim

/-- Exact classification if the published degree test is kept. -/
theorem fixed_iff (hR : 2 ≤ R) (code : World α → Bool) :
    KeepsDecoder R code ↔ ∀ g, code g = leafBit g ∨ Flexible g := by
  constructor
  · intro ok g
    by_cases eq : code g = leafBit g
    · exact Or.inl eq
    refine Or.inr ((flexible_iff hR g).mpr fun o => ?_)
    exact two_inputs _ _ _ eq ((ok g o).trans (leaf_correct hR g o).symm)
  · intro h g o
    rw [← leaf_correct hR g o]
    rcases h g with eq | free
    · rw [eq]
    have same := (flexible_iff hR g).mp free o
    cases code g <;> cases leafBit g <;> first | exact Iff.rfl | exact same | exact same.symm

theorem KeepsDecoder.sufficient {code : World α → Bool} (h : KeepsDecoder R code) :
    (problem α R).Sufficient code := ⟨byDegree, h⟩

/-- There is one free Boolean choice per flexible graph, even with this decoder fixed. -/
noncomputable def fixedEquiv (α : Type) [Fintype α] [DecidableEq α] (hR : 2 ≤ R) :
    ({g : World α // Flexible g} → Bool) ≃ {b : World α → Bool // KeepsDecoder R b} where
  toFun f := ⟨fun g => if h : Flexible g then f ⟨g, h⟩ else leafBit g, by
    apply (fixed_iff hR _).mpr
    intro g
    split
    · exact Or.inr ‹Flexible g›
    · exact Or.inl rfl⟩
  invFun b g := b.val g.val
  left_inv f := by
    funext g
    simp [g.property]
  right_inv b := by
    apply Subtype.ext
    funext g
    by_cases h : Flexible g
    · simp [h]
    · have eq := ((fixed_iff hR _).mp b.property g).resolve_right h
      simp [h, eq]

theorem count_fixed (α : Type) [Fintype α] [DecidableEq α] (hR : 2 ≤ R) :
    Nat.card {b : World α → Bool // KeepsDecoder R b} = 2 ^ Nat.card {g : World α // Flexible g} := by
  rw [Nat.card_congr (fixedEquiv α hR).symm, Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- A graph flexible for the fixed decoder cannot have any incident conflict. -/
theorem flexible_isolated (hR : 2 ≤ R) {g : World α} (hf : Flexible g) (q : World α) :
    ¬ (problem α R).conflict.Adj g q := by
  rintro ⟨o, eq, diff⟩
  apply diff
  rw [← leaf_correct hR g o, ← leaf_correct hR q o, ← eq]
  have same := (flexible_iff hR g).mp hf o
  cases leafBit g <;> cases leafBit q <;> first | exact Iff.rfl | exact same | exact same.symm

omit [DecidableEq α] in
theorem cubic_flexible {g : World α} (cub : ∀ v, g.val.degree v = 3) : Flexible g := by
  intro o
  have none (d : ℕ) (hd : d ≠ 3) :
      qualifying (fun x => g.val.neighborFinset x) o d = ∅ := by
    ext v
    simp [qualifying, cub, Ne.symm hd]
  rw [none 1 (by decide), none 2 (by decide)]

omit [DecidableEq α] in
theorem cycle_flexible {g : World α} (reg : ∀ v, g.val.degree v = 2) : Flexible g := by
  intro o
  have no : qualifying (fun x => g.val.neighborFinset x) o 1 = ∅ := by
    ext v
    simp [qualifying, reg]
  have all : qualifying (fun x => g.val.neighborFinset x) o 2 = g.val.neighborFinset o := by
    apply filter_true_of_mem
    intro w hw
    rw [mem_neighborFinset] at hw
    exact ⟨o, by rw [mem_neighborFinset]; exact hw.symm, by simp [reg]⟩
  simp [no, all, reg]

/-- The concrete alternative from the motivating question. -/
noncomputable def leafOrCubic (g : World α) : Bool :=
  decide ((∃ v, g.val.degree v = 1) ∨ ∀ v, g.val.degree v = 3)

theorem alternative_keeps (α : Type) [Fintype α] [DecidableEq α] (hR : 2 ≤ R) :
    KeepsDecoder R (leafOrCubic (α := α)) := by
  apply (fixed_iff hR _).mpr
  intro g
  by_cases cub : ∀ v, g.val.degree v = 3
  · exact Or.inr (cubic_flexible cub)
  · exact Or.inl (by simp [leafOrCubic, leafBit, cub])

end OneEdge
