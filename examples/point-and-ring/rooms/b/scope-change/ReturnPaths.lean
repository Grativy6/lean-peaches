import Mathlib.Logic.Relation

/-! Represent a signed return from tick j to tick i by the ordered pair
(i,j). This reverses all arrows together for the path calculation.
D can be any declared family of sets of ignored interval names. -/
namespace RingLab.ReturnPaths
open Relation

abbrev Graph := Nat → Nat → Prop

def rising (G : Graph) := ∀ i j, G i j → i < j
def kept (G d : Graph) : Graph := fun i j => G i j ∧ ¬d i j
def route (G d : Graph) : Graph := TransGen (kept G d)
def cover (R : Graph) (i j : Nat) := R i j ∧ ¬∃ t, R i t ∧ R t j
def essential (D : Graph → Prop) (G : Graph) : Graph :=
  fun i j => ∃ d, D d ∧ cover (route G d) i j

variable {G H d : Graph} {D : Graph → Prop} {i j : Nat}

theorem ordered (up : rising G) (path : route G d i j) : i < j := by
  induction path with
  | single h => exact up _ _ h.1
  | tail _ h ih => exact Nat.lt_trans ih (up _ _ h.1)

theorem direct (h : cover (route G d) i j) : kept G d i j := by
  obtain ⟨path,no⟩ := h
  cases path with
  | single edge => exact edge
  | @tail t _ before edge => exact (no ⟨t,before,.single edge⟩).elim

theorem retained (h : essential D G i j) : G i j := by
  obtain ⟨_,_,c⟩ := h
  exact (direct c).1

theorem rebuild (up : rising G) (ok : D d) {i j : Nat} (path : route G d i j) :
    route (essential D G) d i j := by
  by_cases step : ∃ t, route G d i t ∧ route G d t j
  · obtain ⟨t,left,right⟩ := step
    have a := ordered up left
    have b := ordered up right
    exact TransGen.trans (rebuild up ok left) (rebuild up ok right)
  · have c : cover (route G d) i j := ⟨path,step⟩
    exact .single ⟨⟨d,ok,c⟩,(direct c).2⟩
termination_by j-i
decreasing_by all_goals omega

theorem reduction (up : rising G) (ok : D d) :
    route (essential D G) d = route G d := by
  funext x y
  apply propext
  refine ⟨?_,rebuild up ok⟩
  intro path
  induction path with
  | single edge => exact .single ⟨retained edge.1,edge.2⟩
  | tail _ edge ih => exact .tail ih ⟨retained edge.1,edge.2⟩

theorem exact_summary (up : rising G) (up' : rising H) :
    essential D G = essential D H ↔ ∀ d, D d → route G d = route H d := by
  constructor
  · intro eq skip ok
    rw [←reduction up ok,eq,reduction up' ok]
  · intro same
    funext x y
    apply propext
    constructor
    · rintro ⟨skip,ok,c⟩
      rw [same skip ok] at c
      exact ⟨skip,ok,c⟩
    · rintro ⟨skip,ok,c⟩
      rw [←same skip ok] at c
      exact ⟨skip,ok,c⟩

def plus (G E : Graph) : Graph := fun x y => G x y ∨ E x y

theorem add_paths (E : Graph) (eq : route G d = route H d) (path : route (plus G E) d i j) :
    route (plus H E) d i j := by
  have each : ∀ x y, kept (plus G E) d x y → route (plus H E) d x y := by
    rintro x y ⟨old|new,live⟩
    · have walk : route H d x y := by
        rw [←eq]
        exact .single ⟨old,live⟩
      clear old live
      induction walk with
      | single h => exact .single ⟨Or.inl h.1,h.2⟩
      | tail _ h ih => exact .tail ih ⟨Or.inl h.1,h.2⟩
    · exact .single ⟨Or.inr new,live⟩
  induction path with
  | single h => exact each _ _ h
  | tail _ h ih => exact TransGen.trans ih (each _ _ h)

theorem merge (E : Graph) (eq : route G d = route H d) :
    route (plus G E) d = route (plus H E) d := by
  funext x y
  exact propext ⟨add_paths E eq,add_paths E eq.symm⟩

#print axioms ordered
#print axioms direct
#print axioms retained
#print axioms rebuild
#print axioms reduction
#print axioms exact_summary
#print axioms add_paths
#print axioms merge
end RingLab.ReturnPaths
