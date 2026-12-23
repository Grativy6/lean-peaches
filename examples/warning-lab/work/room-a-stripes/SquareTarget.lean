import SharperSquare

noncomputable section
namespace Stripes.SquareTest
open Center Slide
open Moments (high_int)

variable {u v z n d h l s r : ℕ} {C : ℚ}

theorem short_order {x : ℤ} (ord : OrderTwo r x) (small : x.natAbs < 2^h) : r < h := by
  have dv := Int.natAbs_dvd_natAbs.mpr ord.lower
  rw [Int.natAbs_pow] at dv
  have le : 2^r ≤ x.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr ord.ne_zero) dv
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (le.trans_lt small)

theorem pair_order (a : OrderTwo r (u:ℤ))
    (b : OrderTwo l ((u:ℤ)-v)) (c : OrderTwo s ((u:ℤ)+v)) :
    l ≤ r+1 ∨ s ≤ r+1 := by
  have both := a.mul (OrderTwo.pow 1)
  by_contra! large
  apply both.upper
  have left := dvd_trans (pow_dvd_pow (2:ℤ) large.1) b.lower
  have right := dvd_trans (pow_dvd_pow (2:ℤ) large.2) c.lower
  convert dvd_add left right using 1
  ring

/-- Compare two readings of the same target. Multiplication by
    u² keeps the cost of an even offset. The argument never divides
    by the coefficient. -/
theorem same_target (left : High (C*(u:ℚ)^2-z) n) (right : High (C*(v:ℚ)^2-z) n)
    (positive : 0 < u) (target : OrderTwo d (z:ℤ)) (cap : u+v < 2^h)
    (room : h+d < n) : u=v := by
  by_contra diff
  obtain ⟨r,a⟩ := OrderTwo.exists_of_ne (show (u:ℤ)≠0 by omega)
  obtain ⟨l,b⟩ := OrderTwo.exists_of_ne (show (u:ℤ)-v≠0 by omega)
  obtain ⟨s,c⟩ := OrderTwo.exists_of_ne (show (u:ℤ)+v≠0 by omega)
  have small := pair_order a b c
  have lo := short_order b (by omega : ((u:ℤ)-v).natAbs < 2^h)
  have hi := short_order c (by omega : ((u:ℤ)+v).natAbs < 2^h)
  have exactZ : Exact (z:ℚ) d := by simpa using Run.of_order target
  have hit : Exact (C*(u:ℚ)^2) d := by
    simpa using exactZ.add (left.of_le (by omega))
  have first : Exact ((u:ℚ)-v) l := by simpa using Run.of_order b
  have last : Exact ((u:ℚ)+v) s := by simpa using Run.of_order c
  have weight : Exact (u:ℚ) r := by simpa using Run.of_order a
  have high := (left.sub right).mul weight.sq.high
  have close := (hit.mul (first.mul last)).le (b:=↑n+2*r) (by
    convert high using 1
    ring)
  omega

end Stripes.SquareTest
