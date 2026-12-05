import clients.MovingPair
import clients.ResiduePairMoment

/-! The general period price applied to the moving labels from the RH square-budget worksheet. -/

namespace CleanPeaches.ResiduePairMoment
open Finset

/-- Apply the tail estimate to the actual moving-pair curvature used by the square bill.
The first new address after the initial block is the period L itself. -/
theorem moving_curvature_tail (H W : ℕ) :
    let q := H+3
    let L := q*(q+1)
    MovingPair.curvature H (L-1+W) - MovingPair.curvature H (L-1) ≤
      (2*(L : ℚ)+1)/(6*L) := by
  let q := H+3
  let L := q*(q+1)
  have hq : 0 < q := by dsimp [q]; omega
  have hL : 0 < L := Nat.mul_pos hq (Nat.succ_pos q)
  have hc : q.Coprime (q+1) := by simp [Nat.Coprime, Nat.gcd_self_add_right]
  have val (k : ℕ) : ((MovingPair.pair H).value k)^2 = squareAt q (q+1) k := by
    rw [MovingPair.pair, ResidueRow.invisiblePair_value]
    rfl
  change MovingPair.curvature H (L-1+W) - MovingPair.curvature H (L-1) ≤ (2*(L : ℚ)+1)/(6*L)
  have changeWindow : MovingPair.curvature H (L-1+W) - MovingPair.curvature H (L-1) =
      ∑ j ∈ range W, weightedAt q (q+1) (L+j) := by
    unfold MovingPair.curvature
    rw [sum_range_add, add_sub_cancel_left]
    apply sum_congr rfl
    intro j _
    rw [val, show L-1+j+1 = L+j by omega]
    unfold weightedAt
    have h : (((L-1+j : ℕ) : ℚ)+1) = ((L+j : ℕ) : ℚ) := by exact_mod_cast
      (show L-1+j+1 = L+j by omega)
    rw [show (((L-1+j : ℕ) : ℚ)+2) = ((L+j : ℕ) : ℚ)+1 by linarith, h]
  rw [changeWindow]
  have upper := window_upper hq (Nat.succ_pos q) hL W
  rw [hc.lcm_eq_mul, adjacent_mean] at upper
  have e : (L : ℚ) = (q : ℚ)*(q+1) := by simp [L]
  calc
    _ ≤ (((q : ℚ)*(q+1)+1)/6)/L + (L : ℚ)*(((q : ℚ)*(q+1)+1)/6)/(L*(L+1)) := upper
    _ = (2*(L : ℚ)+1)/(6*L) := by rw [← e]; field_simp; ring

end CleanPeaches.ResiduePairMoment
