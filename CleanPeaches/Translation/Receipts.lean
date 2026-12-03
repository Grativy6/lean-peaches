/-
Finite receipt construction from Christopher Daniel Pang's Single-Cut Transport Lemma
v1.0, Theorem 9 (SCT-29), DOI 10.5281/zenodo.24770855. This Mathlib realization
keeps the decoder on the reachable pairs. The published capacity proof is a separate theorem.
-/
module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic

@[expose] public section
noncomputable section
open scoped Classical

namespace CleanPeaches.CorpusReceipt

variable {X Y Z A : Type*}

/-- A decoder only has to handle observation/receipt pairs actually produced by a state. -/
def Decodes (f : X → Y) (g : X → Z) (r : X → A) : Prop :=
  ∃ d : Set.range (fun x ↦ (f x, r x)) → Z,
    ∀ x, d ⟨(f x,r x),⟨x,rfl⟩⟩ = g x

/-- The only obstruction is a collision that changes the requested answer. -/
theorem decodes_iff (f : X → Y) (g : X → Z) (r : X → A) :
    Decodes f g r ↔ ∀ x x', f x = f x' → r x = r x' → g x = g x' := by
  constructor
  · rintro ⟨d,hd⟩ x x' hf hr
    have same : (⟨(f x,r x),⟨x,rfl⟩⟩ : Set.range (fun z ↦ (f z,r z))) =
        ⟨(f x',r x'),⟨x',rfl⟩⟩ := Subtype.ext (Prod.ext hf hr)
    rw [← hd x, ← hd x', same]
  · intro separate
    refine ⟨fun p ↦ g p.property.choose, fun x ↦ ?_⟩
    let p : Set.range (fun z ↦ (f z,r z)) := ⟨(f x,r x),⟨x,rfl⟩⟩
    exact separate p.property.choose x (congrArg Prod.fst p.property.choose_spec)
      (congrArg Prod.snd p.property.choose_spec)

/-- Distinct target answers reachable at one retained reading. -/
def answers [Fintype X] (f : X → Y) (g : X → Z) (y : Y) : Finset Z :=
  (Finset.univ.filter fun x ↦ f x = y).image g

theorem mem_answers [Fintype X] (f : X → Y) (g : X → Z) (y : Y) (z : Z) :
    z ∈ answers f g y ↔ ∃ x, f x = y ∧ g x = z := by simp [answers]

/-- Theorem 9 as a comparison against an arbitrary finite receipt alphabet. Different
retained outputs may reuse exactly the same labels. -/
theorem alphabet_iff [Fintype X] [Fintype A] (f : X → Y) (g : X → Z) :
    (∃ r : X → A, Decodes f g r) ↔ ∀ y, (answers f g y).card ≤ Fintype.card A := by
  constructor
  · rintro ⟨r,decode⟩ y
    have separate := (decodes_iff f g r).1 decode
    have witness (z : ↥(answers f g y)) := (mem_answers f g y z.val).1 z.property
    let pick (z : ↥(answers f g y)) := (witness z).choose
    have right (z : ↥(answers f g y)) : f (pick z) = y ∧ g (pick z) = z.val :=
      (witness z).choose_spec
    let code (z : ↥(answers f g y)) := r (pick z)
    have inj : Function.Injective code := by
      intro z w equal
      have hg := separate (pick z) (pick w) ((right z).1.trans (right w).1.symm) equal
      exact Subtype.ext ((right z).2.symm.trans (hg.trans (right w).2))
    simpa using Fintype.card_le_of_injective code inj
  · intro h
    let E (y : Y) : ↥(answers f g y) ↪ A :=
      Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using h y))
    let tag (y : Y) (x : X) (hx : f x = y) :=
      E y ⟨g x,(mem_answers f g y (g x)).2 ⟨x,hx,rfl⟩⟩
    let r (x : X) := tag (f x) x rfl
    have move (x : X) (y : Y) (hx : f x = y) : r x = tag y x hx := by
      subst y
      rfl
    refine ⟨r,(decodes_iff f g r).2 ?_⟩
    intro x w hf hr
    have heq : tag (f x) x rfl = tag (f x) w hf.symm := hr.trans (move w (f x) hf.symm)
    exact congrArg Subtype.val ((E (f x)).injective heq)

/-- The largest answer count at any reachable reading. -/
def maxAnswers [Fintype X] (f : X → Y) (g : X → Z) : ℕ :=
  Finset.univ.sup fun x ↦ (answers f g (f x)).card

theorem maxAnswers_le_iff [Fintype X] (f : X → Y) (g : X → Z) (n : ℕ) :
    maxAnswers f g ≤ n ↔ ∀ y, (answers f g y).card ≤ n := by
  simp only [maxAnswers, Finset.sup_le_iff, Finset.mem_univ, forall_const]
  constructor
  · intro h y
    by_cases hy : ∃ x, f x = y
    · obtain ⟨x,rfl⟩ := hy
      exact h x
    · have empty : answers f g y = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun z hz ↦ by
        obtain ⟨x,hx,-⟩ := (mem_answers f g y z).1 hz
        exact hy ⟨x,hx⟩
      simp [empty]
  · exact fun h x ↦ h (f x)

/-- The least fixed-width binary receipt length is the ceiling of the binary logarithm
of the largest number of requested answers on a fibre. -/
theorem bits_iff [Fintype X] (f : X → Y) (g : X → Z) (bits : ℕ) :
    (∃ r : X → Fin (2 ^ bits), Decodes f g r) ↔ Nat.clog 2 (maxAnswers f g) ≤ bits := by
  rw [alphabet_iff, Nat.clog_le_iff_le_pow (by decide : 1 < 2), maxAnswers_le_iff]
  simp

end CleanPeaches.CorpusReceipt
