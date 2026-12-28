import Couple10
import Limits10
import Twenty10

namespace Window.Digit
open Finset Seven BinarySlices.Ticket

theorem minimal {q : ℕ} (pos : 0<q) (w : Weights) (ok : distinct q w) : 20≤q := by
  by_contra! lt
  obtain ⟨f,g,e,a,b⟩ := normal pos lt ((reduction q w).mp ok)
  have keep : passed q=true := List.any_eq_true.mpr ⟨_,a,detected g e b⟩
  exact Bool.noConfusion ((none_small lt).symm.trans keep)

theorem price_equivalence (u : ℕ) :
    (∃ q : ℕ, 0<q ∧ q≤u ∧ ∃ w, distinct q w) ↔ 20≤u := by
  constructor
  · rintro ⟨_,p,l,w,h⟩
    exact (minimal p w h).trans l
  · exact fun h => ⟨20,by decide,h,price,works⟩
end Window.Digit
