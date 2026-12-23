import WideGap
import OddPrice
import BeyondView

noncomputable section
namespace Stripes.Moments
open Window.Settling Window.Roots Density Center Flow Finset

variable {a d k i : ℕ} {γ : ℤ}

theorem third_bound (positive : 2 ≤ a) (hit : Exact (moment a k 3) γ) :
    -(3*(Nat.log 2 a:ℤ)) ≤ γ := by
  apply hit.le
  apply High.sum
  intro j mem
  obtain ⟨diff,lo⟩ := mem_erase.mp mem
  obtain ⟨r,bound,price⟩ := natural_difference diff.symm
  have cube : Exact (((a:ℚ)-j)^3) (3*(r:ℤ)) := by
    simpa [pow_succ,show 2*(r:ℤ)+r=3*(r:ℤ) by ring] using price.sq.mul price
  apply ((weight (mem_range_succ_iff.mp lo)).div cube).high.of_le
  by_cases less : j ≤ a
  · rw [max_eq_left less] at bound
    omega
  rw [max_eq_right (by omega : a ≤ j)] at bound
  have cost := three_log j
  have large := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2^1 ≤ a)
  omega

/-- The two simultaneous moment requirements now follow from the
    disk labels alone. No small-case table enters this theorem. -/
theorem both_orders (old : 4 ≤ i) (lo : a < 2^i) (high : 16 ≤ a)
    (three : symbol k a i=3) (left : symbol k a (i+1)=0) :
    High (moment a k 1) (2*(i:ℤ)-3*Nat.log 2 a) ∧
    High (moment a k 2) ((i:ℤ)-3*Nat.log 2 a) := by
  have le := (symbol_small (by rw [pow_succ];omega : a < 2^(i+1)) left).1
  obtain ⟨_,_,test,third,_⟩ := witnesses old lo (by omega) three left
  have cost := third_bound (by omega) third
  have upper := test.price
  exact ⟨test.linear.of_le (by omega),test.quadratic.of_le (by omega)⟩

/-- Only the old finite profile checks remain at the step from an
    odd total to both rational moment constraints. -/
theorem odd_orders (check : LocalChecks k) (odd : Odd (k-(places k).card)) :
    ∃ i a, i < Phase.horizon k ∧ 1574122160956548404565 ≤ i ∧ 2^72 ≤ a ∧ a ≤ k ∧
      a ≤ 3*(i+1) ∧ a < 2^i ∧ symbol k a i=3 ∧ symbol k a (i+1)=0 ∧
      High (moment a k 1) (2*(i:ℤ)-3*Nat.log 2 a) ∧
      High (moment a k 2) ((i:ℤ)-3*Nat.log 2 a) := by
  obtain ⟨d,x,endAt,depth,width,inside,bound,lo,t,l,_⟩ := odd_event check odd
  exact ⟨d,x,endAt,depth,width,inside,bound,lo,t,l,both_orders (by omega) lo (by omega) t l⟩

theorem first_nine :
    SameView 1082027908414798 26496745749838 9 :=
  common_view (e:=45) (by decide) (by decide)

end Stripes.Moments
