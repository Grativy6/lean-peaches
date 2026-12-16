import Cards

namespace PrimeWorkshop.Cards
open Finset
variable {ι : Type*} [DecidableEq ι]

/-- Knowing that exactly q remain, without their identities. -/
theorem hidden (s t : Finset ι) (sub : t ⊆ s) (q : ℕ) :
    (∀ u ⊆ s, u.card = q → ∃ i ∈ u, i ∈ t) ↔ s.card < t.card + q := by
  rw [← Finset.card_sdiff_add_card_eq_card sub]
  constructor
  · intro h
    by_contra! le
    obtain ⟨u,hu,eq⟩ := Finset.exists_subset_card_eq (by omega : q ≤ (s \ t).card)
    obtain ⟨i,hi,ht⟩ := h u (hu.trans Finset.sdiff_subset) eq
    exact (Finset.mem_sdiff.mp (hu hi)).2 ht
  intro lt u hu eq
  by_contra! bad
  have inc : u ⊆ s \ t := fun i hi => Finset.mem_sdiff.mpr ⟨hu hi,bad i hi⟩
  have le := Finset.card_le_card inc
  omega

abbrev Name := Fin 6
def ring : Name → Finset Name := ![{0,1},{1,2},{2,3},{3,4},{4,5},{5,0}]
def split : Name → Finset Name := ![{0,1},{1,2},{2,0},{3,4},{4,5},{5,3}]

/-- A finite certificate for a proposed shortest selection. -/
def check (b : Name → Finset Name) (t : Finset Name) (n : ℕ) : Prop :=
  (∀ i, (b i).card = 2) ∧ (∀ a, #{i | a ∈ b i} = 2) ∧
  covers b univ ∧ covers b t ∧ t.card = n ∧
  ∀ u : Finset Name, covers b u → n ≤ u.card

instance (b : Name → Finset Name) (t : Finset Name) : Decidable (covers b t) := by
  unfold covers
  infer_instance

instance (b : Name → Finset Name) (t : Finset Name) (n : ℕ) : Decidable (check b t n) := by
  unfold check
  infer_instance

set_option maxRecDepth 5000 in
theorem prices : check ring {0,2,4} 3 ∧ check split {0,1,3,4} 4 := by decide +kernel

theorem exact_cost (b : Name → Finset Name) (t : Finset Name) (n : ℕ) (h : check b t n) :
    Routes.keeps (routes b) value (deck univ) (deck t) 1 ∧ t.card = n ∧
    ∀ u : Finset Name, Routes.keeps (routes b) value (deck univ) (deck u) 1 → n ≤ u.card := by
  obtain ⟨_,_,full,ht,sz,lower⟩ := h
  exact ⟨(criterion b univ t full).mpr ht,sz,fun u hu =>
    lower u ((criterion b univ u full).mp hu)⟩

#print axioms hidden
#print axioms prices
#print axioms exact_cost

end PrimeWorkshop.Cards
