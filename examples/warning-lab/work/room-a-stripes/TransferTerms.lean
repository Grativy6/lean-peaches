import ShorterWord

noncomputable section
namespace Stripes.Continue
open Center Density Moments Run Reflection

variable {a n p d N j k l m i : ℕ}

/-- The j=2 contribution to the reflected difference has exactly
    p+1 powers of two, since the two allowances have opposite parity. -/
theorem exact_second (g : Shape a n p) (pair : Paired a m k l) (high : p < m) :
    Exact ((w l 2:ℚ)-w k 2) ((p:ℤ)+1) := by
  cases a with
  | zero => have := g.size;omega
  | succ b =>
    have dv := (pair.reduce high).high
    have step : (2:ℤ)^(p+1) ∣ ((l:ℤ)+k-1)-(b-1) := by
      rwa [show (l:ℤ)+k-1-(b-1)=l-(b-k) by ring]
    have cost : OrderTwo p ((b:ℤ)-1) := by
      obtain ⟨u,ord⟩ := OrderTwo.exists_of_ne (show (b:ℤ)-1≠0 by have := g.size;omega)
      have price := of_order ord
      rw [show (((b:ℤ)-1:ℤ):ℚ)=((b+1:ℕ):ℚ)-2 by push_cast;ring] at price
      have eq := price.unique g.two
      rwa [show p=u by omega]
    have prod : OrderTwo p ((l:ℤ)+k-1) := by
      simpa using cost.add step
    have odd : OrderTwo 0 ((l:ℤ)-k) := by
      have even := dvd_trans (pow_dvd_pow (2:ℤ) (by have := g.gap;omega : 1 ≤ p)) prod.lower
      rw [pow_one] at even
      exact OrderTwo.unit (by omega)
    rw [← Int.cast_sub,two_value,two_value,show 2*(l:ℤ)*(l-1)-2*k*(k-1)=
      (2:ℤ)^1*((l:ℤ)-k)*(l+k-1) by ring]
    convert of_order (((OrderTwo.pow 1).mul odd).mul prod) using 1
    omega

theorem high_log (large : 6 ≤ j) : 2*Nat.log 2 j+2 ≤ j := by
  by_cases short : j ≤ 15
  · interval_cases j <;> decide
  have high := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2^4 ≤ j)
  have := three_log j
  omega

theorem denominator_bound {u : ℕ} (g : Shape a n p) (pos : 0 < j) (diff : j≠2)
    (out : j≠a) (price : Exact ((a:ℚ)-j) u) : 2*u ≤ j := by
  by_cases large : 6 ≤ j
  · obtain ⟨v,le,same⟩ := g.difference pos diff out
    have := price.unique same
    have := high_log large
    omega
  have eq : ((a:ℚ)-j)=(((a:ℤ)-j:ℤ):ℚ) := by simp
  have gap := g.gap
  have zero := g.even
  have four : (4:ℤ) ∣ (a:ℤ)-2 := by
    have cost := high_int.mp (show High ((((a:ℤ)-2):ℤ):ℚ) (2:ℕ) from
      by simpa using g.two.high.of_le (by omega : ((2:ℕ):ℤ) ≤ p))
    exact cost
  have head := price.high
  rw [eq,high_int] at head
  by_contra! more
  have twice := dvd_trans (pow_dvd_pow (2:ℤ) (by omega : 1≤u)) head
  rw [pow_one] at twice
  have top := dvd_trans (pow_dvd_pow (2:ℤ) (by omega : 2≤u)) head
  norm_num at top
  omega

theorem other_square (g : Shape a n p) (pos : 0 < j) (diff : j≠2)
    (out : j≠a) (k : ℕ) : High ((w k j:ℚ)/((a:ℚ)-j)^2) 0 := by
  by_cases le : j ≤ k
  · obtain ⟨u,_,price⟩ := g.difference pos diff out
    have := denominator_bound g pos diff out price
    exact ((weight le).div price.sq).high.of_le (by omega)
  simp [High,w,Nat.choose_eq_zero_of_lt (by omega : k<j)]

theorem square_difference (g : Shape a n p) (diff : j≠2) (out : j≠a) (l k : ℕ) :
    High (((w l j:ℚ)-w k j)/((a:ℚ)-j)^2) 0 := by
  by_cases z : j=0
  · simp [z,w,High]
  rw [sub_div]
  exact (other_square g (by omega) diff out l).sub (other_square g (by omega) diff out k)

theorem high_inputs (t : Transfer k a n p d)
    (pair : Paired a (precision a (Run.cost k a) d) k l) (large : a ≤ l) :
    High ((w l a:ℚ)-w k a) ((baseOrder d p:ℤ)+4) ∧
    High (moment a l 1-moment a k 1) ((baseOrder d p:ℤ)-d+4) := by
  obtain ⟨old,less,_,le,high⟩ := t.terms
  have inside := t.shorter
  have small : (k.choose a).factorization 2 < d-3 := by
    by_contra! bad
    exact inside.not_gt (borrow_word le (by omega : 0 < d-3) bad)
  have fee := t.price.1
  have even := t.shape.even
  cases a with
  | zero => have := t.shape.size;omega
  | succ b =>
    constructor
    · rw [← Int.cast_sub,show (baseOrder d p:ℤ)+4=((baseOrder d p+4:ℕ):ℤ) by omega,high_int]
      exact pair.constant_change even (by unfold precision;omega)
    · have eq : (baseOrder d p:ℤ)-d+4=((baseOrder d p-d+4:ℕ):ℤ) := by unfold baseOrder;omega
      have cap : (b+1) ≤ k%2^(d-4+1) := by rwa [show d-4+1=d-3 by omega]
      rw [eq]
      unfold Run.cost at fee
      exact pair.linear even cap large (by unfold baseOrder at *;omega)
        (by unfold multiplier precision;rw [Nat.add_sub_cancel];unfold Run.cost baseOrder at *;omega)
        (by unfold baseOrder at *;omega)

end Stripes.Continue
