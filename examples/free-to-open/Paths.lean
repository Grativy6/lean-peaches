import Std

/-! Reachability, forward-closed cuts, and insertion of one directed edge. -/

namespace Peach151

abbrev Rel (α : Type) := α → α → Prop

variable {α : Type}

/-- A finite directed path, including the path of length zero. -/
inductive Reach (r : Rel α) (a : α) : α → Prop where
  | refl : Reach r a a
  | tail {b c : α} : Reach r a b → r b c → Reach r a c

def Acyclic (r : Rel α) : Prop :=
  ∀ x y, r x y → ¬ Reach r y x

def Insert (r : Rel α) (p c : α) : Rel α :=
  fun x y => r x y ∨ (x = p ∧ y = c)

/-- A forward-closed set that separates the start from the target. -/
def Cut (r : Rel α) (c p : α) : Prop :=
  ∃ S : α → Prop, S c ∧ ¬ S p ∧ ∀ x y, S x → r x y → S y

theorem reach_refl (r : Rel α) (x : α) : Reach r x x :=
  .refl

theorem reach_step {r : Rel α} {x y : α} (h : r x y) : Reach r x y :=
  .tail .refl h

theorem reach_trans {r : Rel α} {x y z : α} (h : Reach r x y) (k : Reach r y z) :
    Reach r x z := by
  induction k with
  | refl => exact h
  | tail _ edge ih => exact .tail ih edge

theorem reach_mono {r s : Rel α} {x y : α} (le : ∀ i j, r i j → s i j)
    (h : Reach r x y) : Reach s x y := by
  induction h with
  | refl => exact .refl
  | tail _ edge ih => exact .tail ih (le _ _ edge)

theorem cut_iff {r : Rel α} {c p : α} : Cut r c p ↔ ¬ Reach r c p := by
  constructor
  · rintro ⟨S, start, outside, closed⟩ path
    apply outside
    clear outside
    induction path with
    | refl => exact start
    | tail _ edge ih => exact closed _ _ ih edge
  · intro blocked
    exact ⟨Reach r c, .refl, blocked, fun _ _ path edge => .tail path edge⟩

/-- Even if a path uses the added edge repeatedly, the prefix before its
first use and the suffix after its last use are paths in the original graph. -/
theorem reach_insert_iff {r : Rel α} {p c x y : α} :
    Reach (Insert r p c) x y ↔ Reach r x y ∨ (Reach r x p ∧ Reach r c y) := by
  constructor
  · intro path
    induction path with
    | refl => exact .inl .refl
    | tail _ edge ih =>
      rcases edge with old | ⟨rfl, rfl⟩
      · rcases ih with prePath | ⟨prePath, postPath⟩
        · exact .inl (.tail prePath old)
        · exact .inr ⟨prePath, .tail postPath old⟩
      · exact .inr ⟨ih.elim id And.left, .refl⟩
  · have keep : ∀ i j, r i j → Insert r p c i j := fun _ _ edge => .inl edge
    rintro (old | ⟨prePath, postPath⟩)
    · exact reach_mono keep old
    · exact reach_trans (.tail (reach_mono keep prePath) (.inr ⟨rfl, rfl⟩))
        (reach_mono keep postPath)

/-- In an acyclic graph, inserting p → c is safe exactly when there is
no return path from c to p. Reflexivity rules out a self-loop. -/
theorem insert_iff {r : Rel α} {p c : α} (h : Acyclic r) :
    Acyclic (Insert r p c) ↔ ¬ Reach r c p := by
  constructor
  · intro safe path
    exact safe p c (.inr ⟨rfl, rfl⟩) (reach_insert_iff.mpr (.inl path))
  · intro blocked x y edge back
    rcases edge with old | ⟨rfl, rfl⟩
    · rcases reach_insert_iff.mp back with path | ⟨toParent, fromChild⟩
      · exact h x y old path
      · exact blocked (reach_trans (.tail fromChild old) toParent)
    · exact blocked ((reach_insert_iff.mp back).elim id And.left)

end Peach151
