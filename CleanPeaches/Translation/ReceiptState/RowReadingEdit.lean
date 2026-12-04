module

public import CleanPeaches.Translation.RowOnNine
public import CleanPeaches.Translation.SignedEdit
import Mathlib.Tactic

@[expose] public section

namespace CleanPeaches.Quality.RowReadingEdit

open CleanPeaches.CorpusReceipt

/-- The parameter is the signed change new y minus old y. -/
theorem recalculate (x y change : ℤ) :
    RowOnNine.row (x, y + change) = RowOnNine.row (x, y) - change := by
  have step := SignedEdit.coordinate (![3, -1] : Fin 2 → ℤ) ![x,y] 1 (y + change)
  have difference : RowOnNine.row (x, y + change) - RowOnNine.row (x, y) = -change := by
    simpa [rowSum, RowOnNine.row, Fin.sum_univ_two, sub_eq_add_neg, Function.update] using step
  exact (sub_eq_iff_eq_add.mp difference).trans (by abel)

/-- Changing only y translates the numeric reading and preserves the parity of x. -/
def update (change : ℤ) (p : ℤ × Bool) : ℤ × Bool := (p.1 - change, p.2)

theorem update_injective (change : ℤ) : Function.Injective (update change) := by
  intro p q h
  have value := congrArg Prod.fst h
  change p.1 - change = q.1 - change at value
  have parity := congrArg Prod.snd h
  change p.2 = q.2 at parity
  exact Prod.ext (by omega) parity

/-- An agreed fixed shift of the reading preserves exactly the old distinctions in
the numeric reading and parity pair on the reachable source domain. -/
theorem recover_after_iff {X Y A : Type*} (f : X → Y) (g : X → ℤ × Bool)
    (r : X → A) (change : ℤ) : Decodes f (update change ∘ g) r ↔ Decodes f g r := by
  constructor
  · exact return_answer f g r (fun _ ↦ update change) (fun _ _ _ h ↦ update_injective change h)
  · exact translate_answer f g r (fun _ ↦ update change)

theorem maple_example :
    RowOnNine.row (8,5) = 19 ∧ RowOnNine.row (8,5-3) = 22 ∧ (2 : ℤ) ∣ 8 := by decide

end CleanPeaches.Quality.RowReadingEdit
