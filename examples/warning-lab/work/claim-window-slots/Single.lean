import WideRatio
import AllAllowances
noncomputable section
namespace Window.Slots
open Polynomial Window.K Window.Warning Window.FiniteHits Window.Settling Window.Difference

theorem test_value {k d H m x y j : ℕ} {A B : ℤ[X]}
    (p : Box A d (2^H)) (q : Box B d (2^H)) (diag : Diagonal (cleared k) m A B)
    (px : 0<x) (hy : Extra y k)
    (matchXY : (2:ℤ)^((k-1)*x.log2) ∣ (y:ℤ)-x)
    (ne : (hasseDeriv j (A+C (y:ℤ)*B)).eval (x:ℤ)≠0)
    (atY : d*(x.log2+3)+H+(y.log2+1)+1+cost k ≤ k*y.log2)
    (atX : d*(x.log2+3)+H+(y.log2+1)+1 ≤ (k-1)*x.log2*(m-j)) : False := by
  have dv := binary_divides diag x y j _ _ (hit_size hy atY) matchXY atX
  have lower := absolute_floor ne dv
  have upper := value_size p q x y j px
  exact (Nat.pow_lt_pow_right (by decide : 1<2) (Nat.lt_succ_self _)).not_ge
    (lower.trans upper)

-- Scale the polynomials with the second logarithm only in the wide case.
theorem one_at_most {k x y : ℕ} {T : Type} [CommRing T] [IsDomain T] [CharZero T]
    {R : Finset T} (hk : 16≤k) (full : R.card=k) (zeros : Zeros (cleared k) R)
    (hx : Extra x k) (hy : Extra y k) (big : budget k≤x.log2)
    (near : (2:ℤ)^((k-1)*x.log2) ∣ (y:ℤ)-x)
    (lower : (k-1)*x.log2 ≤ y.log2) : False := by
  have pk : 0<k := by omega
  have px : 0<x := by have := (power_iff _ _).mp hx;omega
  by_cases split : y.log2 < 4*k*x.log2
  · obtain ⟨A,B,p,q,ne,diag⟩ := fixed_pair pk
    obtain ⟨j,le,win⟩ := one_of_two (y:=y) hk zeros full diag ne p q big
    obtain ⟨left,right⟩ := short_bill hk big lower split
    exact test_value p q diag px hy near win left
      (right.trans (Nat.mul_le_mul_left _ (by omega)))
  · have pu : 0<x.log2 := by
      have t := (budget_base hk).trans big
      unfold threshold at t
      omega
    obtain ⟨t,gt,high,lo,up⟩ := wide_scale hk pu (le_of_not_gt split)
    have pt : 0<t := by omega
    obtain ⟨A,B,p,q,ne,diag⟩ := make k t pk pt
    have small : (16*k+1)*t < (R.card-1)*(32*t) := by
      rw [full,←Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right (by omega) pt
    have room : 2*((16*k+1)*t) < R.card*(32*t-1)+(2*t+k+1) := by
      rw [full]
      exact (scale_room (by omega : 3≤k) pt).2
    obtain ⟨j,le,win⟩ := witness zeros (by omega) diag ne p.deg q.deg small room
      x y (nonzero_row k x)
    obtain ⟨left,right⟩ := wide_bill hk big pt lo up
    exact test_value p q diag px hy near win left
      (right.trans (Nat.mul_le_mul_left _ (by omega)))

theorem unique_suffix {k x y : ℕ} (hk : 16≤k)
    (hx : Extra x k) (hy : Extra y k) (big : budget k≤x.log2)
    (xy : x<y) (e : x ≡ y [MOD 2^depth k]) : False := by
  have two : 2≤k := by omega
  have h := (budget_base hk).trans big
  obtain ⟨R,c,z⟩ := earned_roots two hx h
  exact one_at_most hk c z hx hy big (extend two xy.le hx hy h e)
    (farther two xy hx hy h e)

end Window.Slots
