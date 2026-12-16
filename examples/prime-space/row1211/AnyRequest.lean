import Conflict
import ThreePlans

/-! Exact compatibility for *any* collection of required minima. -/
namespace PrimeWorkshop.Pairing

def can (W : ℕ → Prop) :=
  ∃ D, good D ∧ ∀ k, W k → exactAt D k

def other (W : ℕ → Prop) :=
  ∃ D, Second.growing D ∧ ∀ k, W k → (D k).card = Second.price k

theorem first_row (W : ℕ → Prop) :
    can W ↔ ¬(W 2 ∧ W 3 ∧ W 4) := by
  constructor
  · rintro ⟨D,h,ok⟩ ⟨x,y,z⟩
    exact impossible h (ok _ x) (ok _ y) (ok _ z)
  intro h
  have choice : ∃ i : Pay, ¬ W (stage i) := by
    by_cases a : W 2
    · by_cases b : W 3
      · exact ⟨.at4,fun c => h ⟨a,b,c⟩⟩
      exact ⟨.at3,b⟩
    exact ⟨.at2,a⟩
  obtain ⟨j,skip⟩ := choice
  refine ⟨plan j,valid j,?_⟩
  intro k hk
  have ne : k ≠ stage j := fun e => skip (e ▸ hk)
  simp [exactAt,size,ne]

theorem second_row (W : ℕ → Prop) :
    other W ↔ ¬(W 2 ∧ W 4) ∧ ¬(W 3 ∧ W 4) ∧ ¬(W 3 ∧ W 5) := by
  constructor
  · rintro ⟨D,h,ok⟩
    have off (k) (hk : W k) : ¬Second.pays D k := by
      unfold Second.pays
      rw [ok k hk]
      simp
    obtain ⟨a,b,c⟩ := Second.clash h
    exact ⟨fun e => a.elim (off _ e.1) (off _ e.2),
      fun e => b.elim (off _ e.1) (off _ e.2),
      fun e => c.elim (off _ e.1) (off _ e.2)⟩
  rintro ⟨a,b,c⟩
  have choice : ∃ i : Second.When, ¬W (Second.first i) ∧ ¬W (Second.first i+1) := by
    by_cases x : W 3
    · exact ⟨.late,fun y => b ⟨x,y⟩,fun y => c ⟨x,y⟩⟩
    by_cases y : W 4
    · exact ⟨.early,fun z => a ⟨z,y⟩,x⟩
    exact ⟨.middle,x,y⟩
  obtain ⟨j,left,right⟩ := choice
  refine ⟨Second.roster j,Second.solves j,?_⟩
  intro k hk
  have ne : ¬ (Second.first j ≤ k ∧ k ≤ Second.first j+1) := by
    intro bound
    rcases (show k=Second.first j ∨ k=Second.first j+1 by omega) with e|e
    · exact left (e ▸ hk)
    exact right (e ▸ hk)
  simp [Second.amount,ne]

#print axioms first_row
#print axioms second_row
end PrimeWorkshop.Pairing
