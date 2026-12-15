import Mathlib.Data.Set.Basic

/-! Evidence can be added by any contributor. Then a set of contributors
is withdrawn everywhere, and some links are disabled. The observable is
whether any allowed route is still supported. -/
namespace RingLab.Contributors
open Set
variable {Link Author : Type}

/-- Each atom can be supported independently by several contributors. -/
structure Log (Link Author : Type) where
  pressure : Link → Set Author
  turn : Set Link → Set Author

def merge (L E : Log Link Author) : Log Link Author :=
  ⟨fun i => L.pressure i ∪ E.pressure i, fun I => L.turn I ∪ E.turn I⟩

def kept (L : Log Link Author) (gone : Set Author) : Set Link :=
  {i | ∃ a ∈ L.pressure i, a ∉ gone}

def routes (ok : Set Link → Prop) (L : Log Link Author)
    (gone : Set Author) (S : Set Link) : Prop :=
  ∃ I, ok I ∧ I ⊆ S ∧ ∃ a ∈ L.turn I, a ∉ gone

def answer (ok : Set Link → Prop) (L : Log Link Author)
    (gone : Set Author) (S : Set Link) : Prop :=
  routes ok L gone (S ∩ kept L gone)

variable {ok : Set Link → Prop} {L M E : Log Link Author}
  {gone : Set Author} {S : Set Link}

theorem kept_merge : kept (merge L E) gone = kept L gone ∪ kept E gone := by
  ext i
  simp only [kept, mem_ofPred_eq, merge, mem_union]
  constructor
  · rintro ⟨a, ha | ha, live⟩
    · exact Or.inl ⟨a, ha, live⟩
    · exact Or.inr ⟨a, ha, live⟩
  · rintro (⟨a, ha, live⟩ | ⟨a, ha, live⟩)
    · exact ⟨a, Or.inl ha, live⟩
    · exact ⟨a, Or.inr ha, live⟩

theorem routes_merge :
    routes ok (merge L E) gone S ↔ routes ok L gone S ∨ routes ok E gone S := by
  constructor
  · rintro ⟨I, hI, hS, a, ha | ha, live⟩
    · exact Or.inl ⟨I, hI, hS, a, ha, live⟩
    · exact Or.inr ⟨I, hI, hS, a, ha, live⟩
  · rintro (⟨I, hI, hS, a, ha, live⟩ | ⟨I, hI, hS, a, ha, live⟩)
    · exact ⟨I, hI, hS, a, Or.inl ha, live⟩
    · exact ⟨I, hI, hS, a, Or.inr ha, live⟩

def Same (ok : Set Link → Prop) (gone : Set Author) (L M : Log Link Author) :=
  kept L gone = kept M gone ∧ ∀ S, routes ok L gone S ↔ routes ok M gone S

theorem preserved (h : Same ok gone L M) : Same ok gone (merge L E) (merge M E) := by
  constructor
  · rw [kept_merge, kept_merge, h.1]
  · intro A
    rw [routes_merge, routes_merge, h.2 A]

/-- Any surviving contributor may supply all pressure links. -/
def linksOnly (Link Author : Type) : Log Link Author :=
  ⟨fun _ => univ, fun _ => ∅⟩

theorem expose_turns (alive : ∃ a, a ∉ gone) :
    answer ok (merge L (linksOnly Link Author)) gone S ↔ routes ok L gone S := by
  have all : kept (linksOnly Link Author) gone = univ := by
    obtain ⟨a, ha⟩ := alive
    exact eq_univ_of_forall fun _ => ⟨a, mem_univ _, ha⟩
  have none : ¬routes ok (linksOnly Link Author) gone S := by
    rintro ⟨_, _, _, _, ha, _⟩
    exact ha
  rw [answer, kept_merge, all, union_univ, inter_univ, routes_merge, or_iff_left none]

/-- A single additional turn together with a one-link mask tests the link. -/
def oneTurn (i : Link) (Author : Type) : Log Link Author :=
  ⟨fun _ => ∅, fun I => { _a | I = {i} }⟩

theorem expose_link (nonempty : ∀ I, ok I → I.Nonempty)
    (single : ∀ i, ok {i}) (alive : ∃ a, a ∉ gone) (i : Link) :
    answer ok (merge L (oneTurn i Author)) gone {i} ↔ i ∈ kept L gone := by
  have nil : kept (oneTurn i Author) gone = ∅ := by
    ext j
    simp [kept, oneTurn]
  rw [answer, kept_merge, nil, union_empty]
  constructor
  · rintro ⟨I, hI, sub, _⟩
    obtain ⟨j, hj⟩ := nonempty I hI
    obtain ⟨hji, h⟩ := sub hj
    change j = i at hji
    exact hji ▸ h
  · intro h
    obtain ⟨a, ha⟩ := alive
    refine ⟨{i}, single i, ?_, a, Or.inr rfl, ha⟩
    intro j hj
    change j = i at hj
    exact ⟨hj, hj.symm ▸ h⟩

/-- Exact information needed before arbitrary further merging. This is
pointwise in the withdrawn set, so it also applies to a family of losses. -/
theorem all_extensions (nonempty : ∀ I, ok I → I.Nonempty)
    (single : ∀ i, ok {i}) (alive : ∃ a, a ∉ gone) :
    Same ok gone L M ↔ ∀ E : Log Link Author, ∀ S,
      answer ok (merge L E) gone S ↔ answer ok (merge M E) gone S := by
  constructor
  · intro h E' A
    have h' := preserved (E := E') h
    rw [answer, answer, h'.1, h'.2]
  · intro h
    constructor
    · ext i
      simpa only [expose_link nonempty single alive] using h (oneTurn i Author) {i}
    · intro A
      simpa only [expose_turns alive] using h (linksOnly Link Author) A

#print axioms kept_merge
#print axioms routes_merge
#print axioms preserved
#print axioms expose_turns
#print axioms expose_link
#print axioms all_extensions
end RingLab.Contributors
