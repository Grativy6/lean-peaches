import SlopeSpacing

noncomputable section
namespace Stripes.Deep
open Stripes.Continue Center Density Frequency Moments Run Reflection Finset

variable {a n p d m N k l x y z q j u v : ℕ}

/-- At the first transfer, both shifted secants have the same next
    digit. After that, the contribution from the sample at a flips it. -/
theorem fixed_children (t : Transfer k a n p d) (short : N < 2^d)
    (odd : Odd y) (pos : 1 ≤ m) :
    let gap := slope k a d N (m+1) y-slope k a d N (m+1) (y+2^m)
    High gap ((baseOrder d p:ℤ)+m+1) ∧
      (High gap ((baseOrder d p:ℤ)+m+2) ↔ m=1) := by
  have X := odd_price odd
  have Y := odd_price (odd_right odd pos)
  have Z := odd_price (odd_right odd (by omega : 1 ≤ m+1))
  have W := odd_price (odd_right (odd_right odd pos) (by omega : 1 ≤ m+1))
  have inc := step_identity X.ne Y.ne Z.ne W.ne (h:=(2:ℚ)^m)
    (by push_cast;ring) (w k a:ℚ)
  have margin := ordinary_spacing t short y m
  have amt : Exact (w k a:ℚ) (baseOrder d p) := by
    rw [← t.price.1,Run.cost,Nat.cast_add]
    exact weight t.terms.2.2.2.1
  have power : Exact ((2:ℚ)^m) m := by simpa using pow_cost m 1
  have denom := (X.mul Y).mul (Z.mul W)
  have factor := (amt.mul power).div denom
  have top := middle_high odd pos
  dsimp only [slope]
  rw [add_sub_add_comm,← mul_sub,inc,mul_div_right_comm]
  constructor
  · exact (factor.high.mul top.1).of_le (by omega) |>.add (margin.of_le (by omega))
  have ignore {x y : ℚ} {v : ℤ} (high : High y v) : High (x+y) v ↔ High x v :=
    replace_high (by rw [add_sub_cancel_left];exact high)
  rw [ignore margin,mul_scale factor,show (baseOrder d p:ℤ)+m+2-
    (baseOrder d p+m-(0+0+(0+0)))=2 by omega]
  exact top.2

theorem digit_change {X Y : ℚ} {r : ℤ}
    (low : High X r) (other : High Y r) :
    High (X-Y) (r+1) ↔ (High X (r+1) ↔ High Y (r+1)) := by
  refine ⟨replace_high,fun eq => ?_⟩
  by_cases high : High X (r+1)
  · exact high.sub (eq.mp high)
  have right := visible other (mt eq.mpr high)
  have sign : Exact (-Y) r := ⟨neg_ne_zero.mpr right.ne,by rw [padicValRat.neg,right.eq]⟩
  exact sub_eq_add_neg X Y ▸ cancel_equal (visible low high) sign

theorem sibling_change (t : Transfer k a n p d) (short : N < 2^d)
    (odd : Odd y) (pos : 1 ≤ m)
    (same : k%2^(widthAt d m)=l%2^(widthAt d m)) :
    High (slope k a d N (m+1) y-slope l a d N (m+1) (y+2^m))
      ((baseOrder d p:ℤ)+m+2) ↔ m=1 := by
  have drift := same_motion t short (odd_right odd pos) (by omega : 1 ≤ m+1) same
  have fixed := (fixed_children t short odd pos).2
  rw [← fixed]
  apply replace_high
  rw [sub_sub_sub_cancel_left,← neg_sub]
  exact drift.neg.of_le (by omega)

/-- When each branch continues for its own input, the two survivors
    stop together or continue together at m=1. At every m≥2 exactly
    one of them has further continuing extensions. -/
theorem siblings (left : Live k a n p d (m+1) y)
    (right : Live l a n p d (m+1) (y+2^m)) (pos : 1 ≤ m)
    (same : k%2^(widthAt d m)=l%2^(widthAt d m)) (r : Reach d p (m+1) N) :
    (stops k a d p N (m+1) y ↔ stops l a d p N (m+1) (y+2^m)) ↔ m=1 := by
  have both := digit_change (left.slope_floor r) (right.slope_floor r)
  rw [stops,stops,← both,show (baseOrder d p:ℤ)+((m+1:ℕ):ℤ)+1=
    (baseOrder d p:ℤ)+m+2 by omega]
  exact sibling_change left.root r.short left.odd pos same

end Stripes.Deep
