import Bench

/-!
# A test schedule chosen before the first answer

Each entry of a panel fixes the number of trials of that task. A shared
error allowance is costly here. Before seeing the answers, every task has
to be ready for all the mistakes to pile up on that task alone.
-/

namespace Peaches.Fixed

variable {n a b : Nat}

/-- The order of the trials is immaterial for fixed panels.
Any split can be arranged in the prescribed slots for each task. -/
def Realizes (p : Fin n → Nat) (s : Log n) : Prop :=
  ∀ i, s.yes i + s.no i = p i

/-- No single record on this panel has both kinds of explanation. -/
def Separates (a b : Nat) (p : Fin n → Nat) : Prop :=
  ∀ s, Realizes p s →
    ¬ ((∃ w, Fits a b s w ∧ Able w) ∧ (∃ w, Fits a b s w ∧ ¬ Able w))

/-- Concentrate all possibly false failures on one under-tested task.
Give it up to b passes and pass every trial on the other tasks. -/
theorem collision {p : Fin n → Nat} (j : Fin n) (short : p j ≤ a + b) :
    ∃ s, Realizes p s ∧
      (∃ w, Fits a b s w ∧ Able w) ∧ (∃ w, Fits a b s w ∧ ¬ Able w) := by
  let neg := fun i => if i = j then p i - b else 0
  let s : Log n := ⟨fun i => p i - neg i, neg⟩
  refine ⟨s, ?_, two_worlds.mpr ⟨?_, j, ?_⟩⟩
  · intro i
    change p i - neg i + neg i = p i
    apply Nat.sub_add_cancel
    unfold neg
    split <;> omega
  · change Total neg ≤ a
    rw [show Total neg = p j - b from total_single j (fun i => p i - b)]
    omega
  · simp only [s, neg, ite_true]
    omega

/-- Necessary and sufficient coverage, including a panel with no tasks. -/
theorem separates_iff {p : Fin n → Nat} :
    Separates a b p ↔ ∀ i, a + b + 1 ≤ p i := by
  constructor
  · intro good j
    apply Decidable.byContradiction
    intro h
    obtain ⟨s, slots, both⟩ := collision (a := a) (b := b) (p := p) j (by omega)
    exact good s slots both
  · intro cover s slots both
    obtain ⟨limited, j, passes⟩ := two_worlds.mp both
    have fails := Nat.le_trans (le_total s.no j) limited
    have size := slots j
    have enough := cover j
    omega

/-- Exact budget threshold. A uniform panel meets it with equality. -/
theorem budget_iff {budget : Nat} :
    (∃ p : Fin n → Nat, Separates a b p ∧ Total p ≤ budget) ↔
      n * (a + b + 1) ≤ budget := by
  constructor
  · rintro ⟨p, hp, cost⟩
    rw [← total_const]
    exact Nat.le_trans (total_mono (separates_iff.mp hp)) cost
  · intro h
    exact ⟨fun _ => a + b + 1, separates_iff.mpr (fun _ => Nat.le_refl _),
      by rwa [total_const]⟩

private theorem excess {p : Fin n → Nat} {k : Nat} (h : ∀ i, k ≤ p i) :
    Total p = n * k + Total (fun i => p i - k) := by
  rw [← total_const, ← total_add]
  apply congrArg Total
  funext i
  exact (Nat.add_sub_of_le (h i)).symm

/-- Every minimum panel is balanced. A spare trial at one task cannot
compensate for a deficit at another. -/
theorem unique_optimum {p : Fin n → Nat} :
    (Separates a b p ∧ Total p = n * (a + b + 1)) ↔ p = (fun _ => a + b + 1) := by
  constructor
  · rintro ⟨good, cost⟩
    have cover := separates_iff.mp good
    have decomp := excess cover
    funext i
    have lo := cover i
    have hi := le_total (fun j => p j - (a + b + 1)) i
    omega
  · rintro rfl
    exact ⟨separates_iff.mpr (fun _ => Nat.le_refl _), total_const _ _⟩

end Peaches.Fixed
