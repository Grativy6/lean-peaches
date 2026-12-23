import ReflectTail
import MomentOrders

noncomputable section
namespace Stripes.Reflection
open Center Density Moments

variable {k l a z m e : ℕ}

theorem Paired.regular_sum (pair : Paired (a+1) m k l)
    (even : 2 ∣ a+1) (inside : a+1 ≤ k%2^(e+1))
    (room : e+z ≤ a+1+(k.choose (a+1)).factorization 2)
    (enough : multiplier a+z ≤ m) :
    High ((∑ j ∈ Finset.range (a+1), (w l j:ℚ)/(((a+1:ℕ):ℚ)-j))-
      ∑ j ∈ Finset.range (a+1), (w k j:ℚ)/(((a+1:ℕ):ℚ)-j)) z := by
  have change := high_int.mpr (pair.regular_change even inside room enough)
  rw [Int.cast_sub,regular_value,regular_value,← mul_sub,mul_scale (unit_cost a)] at change
  exact change.of_le (by omega)

theorem Paired.linear (pair : Paired (a+1) m k l)
    (even : 2 ∣ a+1) (inside : a+1 ≤ k%2^(e+1)) (long : a+1 ≤ l)
    (room : e+z ≤ a+1+(k.choose (a+1)).factorization 2)
    (enough : multiplier a+z ≤ m) (limit : z ≤ a+2) :
    High (moment (a+1) l 1-moment (a+1) k 1) z := by
  have target : (z:ℤ) ≤ ((a+1:ℕ):ℤ)+1 := by omega
  have first := (remove_late (inside.trans (Nat.mod_le _ _))).of_le target
  have second := (remove_late long).of_le target
  have short := pair.regular_sum even inside room enough
  convert (second.add short).sub first using 1
  ring

/-- A finite working precision for the auxiliary positive representative.
    It pays for both factorials, the desired digits and the final modulus. -/
def precision (a C d : ℕ) := vf (a-1)+vf a+C+2+d

theorem reflected_orders {d C : ℕ} (positive : 0 < a)
    (pair : Paired a (precision a C d) k l) (even : 2 ∣ a)
    (inside : a ≤ k%2^e) (long : a ≤ l)
    (old : 1 ≤ e) (small : e < d)
    (price : C=a+(k.choose a).factorization 2) (cap : d ≤ C) :
    High ((w l a:ℚ)-w k a) ((C:ℤ)+2) ∧
    High (moment a l 1-moment a k 1) ((C:ℤ)-d+2) := by
  cases a with
  | zero => omega
  | succ a =>
    cases e with
    | zero => omega
    | succ u =>
      have le := inside.trans (Nat.mod_le _ _)
      have low : (k.choose (a+1)).factorization 2 < u+1 := by
        by_contra! high
        exact inside.not_gt (borrow_word le (by omega : 0 < u+1) high)
      have exact : (C:ℤ)-d+2=((C-d+2:ℕ):ℤ) := by omega
      constructor
      · rw [← Int.cast_sub,show (C:ℤ)+2=((C+2:ℕ):ℤ) by omega,high_int]
        exact pair.constant_change even (by unfold precision;omega)
      · rw [exact]
        exact pair.linear even inside long (by omega)
          (by unfold multiplier precision;rw [Nat.add_sub_cancel];omega) (by omega)

end Stripes.Reflection
