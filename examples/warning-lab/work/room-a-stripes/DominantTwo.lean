import RightMotion
import ContinuationMotion

noncomputable section
namespace Stripes.Reentry
open Center Density Frequency Moments Finset Run Seeds

variable {A a n p d m N k l b e y j t u q D B W : ℕ}

/-- The term numbered 2 moves strictly before all other terms
    in the first moment. The margin can be tested at the address. -/
structure Dominant (A p : ℕ) : Prop where
  large : 2 < A
  low : 3 ≤ p
  second : Exact ((A:ℚ)-2) p
  margin : ∀ j u : ℕ, 0 < j → j≠2 → j≠A → Exact ((A:ℚ)-j) u →
    Nat.log 2 j + u + 2 ≤ j+p

/-- Add higher bits to a run address. Only the old central sample
    needs a separate inequality among the small indices. -/
theorem higher (g : Shape a n p) (lo : a < 2^d)
    (rem : A%2^d=a) (big : a ≤ A) (size : 2*Nat.log 2 A ≤ 2^d)
    (bound : ∀ u : ℕ, a≠A → Exact ((A:ℚ)-a) u → Nat.log 2 a+u+2 ≤ a+p) :
    Dominant A p := by
  have late := g.length.trans_le (g.depth_bound lo)
  have eq : (A:ℚ)=a+(2:ℚ)^d*(A/2^d:ℕ) := by
    have e := Nat.mod_add_div A (2^d)
    rw [rem] at e
    exact_mod_cast e.symm
  refine ⟨by have := g.size;omega,g.gap,?_,?_⟩
  · have base : Exact ((a:ℚ)-(2:ℕ)) p := by simpa using g.two
    rw [eq]
    simpa using Stripes.Continue.shifted base late (A/2^d)
  intro j u pos two away price
  by_cases old : j=a
  · subst j;exact bound _ away price
  obtain ⟨v,cap,cost⟩ := natural_difference away.symm
  have same := price.unique cost
  have logarithm := Lift.log_bound pos
  have gap := g.gap
  by_cases less : j < 2^d
  · obtain ⟨w,small,first⟩ := natural_difference (Ne.symm old)
    have below := small.trans_lt (Nat.log_lt_of_lt_pow
      (by omega : max a j ≠ 0) (max_lt lo less))
    have move := Stripes.Continue.shifted first below (A/2^d)
    rw [← eq] at move
    obtain ⟨t,limit,atJ⟩ := g.difference pos two old
    have := first.unique atJ
    have := price.unique move
    omega
  rcases le_total A j with left|right
  · rw [max_eq_right left] at cap;omega
  rw [max_eq_left right] at cap
  omega

theorem main_address : Dominant 138 3 := by
  have ten : Shape 10 4 3 := ⟨by decide,by decide,by decide⟩
  refine higher ten (d:=7) (by decide) (by decide) (by decide) (by decide) ?_
  intro u _ eq
  have := eq.unique (show Exact ((138:ℕ)-((10:ℕ):ℚ)) 7 by
    norm_num;simpa using of_order (OrderTwo.pow 7))
  rw [show Nat.log 2 10=3 by decide]
  omega

theorem Dominant.other (g : Dominant A p) (le : b ≤ k) (dv : 2^e ∣ k-b)
    (two : j≠2) (away : j≠A) :
    High (((w k j:ℚ)-w b j)/((A:ℚ)-j)) ((e:ℤ)+1-p+1) := by
  by_cases z : j=0
  · simp [z,w,High]
  obtain ⟨u,_,price⟩ := natural_difference away.symm
  have := g.margin j u (by omega) two away price
  exact ((weight_diff le dv j).div price).of_le (by omega)

end Stripes.Reentry
