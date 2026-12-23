import UniformScale
noncomputable section
namespace Window.Slots
open Polynomial Window.FiniteHits Window.Settling Window.Difference

-- The second construction keeps m fixed at 20 and d at 13k.
-- Spare coefficients substantially reduce the height.
def unitCost (k : ℕ) := (13*k+1)*(cost k+2)+2
def budget (k : ℕ) := 8*unitCost k
def sizeBits (k : ℕ) := (7*unitCost k)/2 + 1

theorem fixed_room (k : ℕ) :
    let d := 13*k
    let L := (7*unitCost k)/2
    let s := d+1+L+(cost k+1)*(d+1)
    (s+2)*k*20 < 2*(L*(d+1)) := by
  intro d L s
  have e : s+2=L+unitCost k := by unfold s d unitCost;ring
  have big : 20*unitCost k ≤ 6*L := by
    unfold L unitCost
    omega
  have p : 0<L := by unfold L unitCost;omega
  have v := Nat.mul_le_mul_right k big
  rw [e]
  unfold d
  nlinarith only [v,p]

theorem fixed_pair {k : ℕ} (hk : 0<k) :
    ∃ A B : ℤ[X], Box A (13*k) (2^sizeBits k) ∧ Box B (13*k) (2^sizeBits k) ∧
      (A≠0 ∨ B≠0) ∧ Diagonal (cleared k) 20 A B := by
  obtain ⟨mon,deg⟩ := cleared_degree k
  exact collision mon deg hk (height k) rfl (fixed_room k)

def wrBits (d H : ℕ) := d+2*H+2*samples d+1

theorem wr_size {P Q : ℤ[X]} {d H : ℕ} (p : Box P d (2^H)) (q : Box Q d (2^H))
    (i : ℕ) (le : i≤2*d) : ((wr P Q).eval (i:ℤ)).natAbs ≤ 2^(wrBits d H) := by
  have deriv {W : ℤ[X]} (w : Box W d (2^H)) : Box W.derivative d (2^(d+H)) := by
    rw [←hasseDeriv_one',pow_add]
    exact w.hasse _
  rw [wr,eval_sub,eval_mul,eval_mul,wrBits,pow_succ,mul_two]
  apply (Int.natAbs_sub_le _ _).trans
  rw [Int.natAbs_mul,Int.natAbs_mul]
  apply Nat.add_le_add
  · apply (Nat.mul_le_mul (eval_bound (deriv p) i le) (eval_bound q i le)).trans
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · apply (Nat.mul_le_mul (eval_bound p i le) (eval_bound (deriv q) i le)).trans
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem size_room {k : ℕ} (hk : 16≤k) :
    wrBits (13*k) (sizeBits k)+2 ≤ budget k := by
  have logBound : (13*k).log2 ≤ k.log2+4 := by
    have a : 13*k < 2^(k.log2+4+1) := by
      rw [show k.log2+4+1=k.log2+1+4 by omega,pow_add]
      have := Nat.lt_log2_self (n:=k)
      omega
    have b := Nat.log2_self_le (by omega : 13*k≠0)
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (b.trans_lt a))
  have fee : 2*((13*k).log2+3)+2 ≤ cost k+2 := by
    have h := Nat.mul_le_mul_right (k.log2+2) hk
    unfold cost
    omega
  have e : 2*samples (13*k)+13*k+5 ≤ unitCost k := by
    have f := Nat.mul_le_mul_right (13*k) fee
    unfold samples unitCost
    nlinarith
  unfold wrBits sizeBits budget
  omega

theorem big_wr {P Q : ℤ[X]} {k x : ℕ} (hk : 16≤k) (lo : budget k≤x.log2)
    (p : Box P (13*k) (2^sizeBits k)) (q : Box Q (13*k) (2^sizeBits k))
    (ne : wr P Q ≠ 0) : (wr P Q).eval (x:ℤ) ≠ 0 := by
  let h := wrBits (13*k) (sizeBits k)
  by_cases pos : 0<(wr P Q).natDegree
  · have le : 2*(13*k) ≤ 2^h := by
      rw [two_mul]
      apply Nat.lt_two_pow_self.le.trans
      apply Nat.pow_le_pow_right (by decide)
      have a : 13*k≤samples (13*k) := by rw [sample_eq];omega
      unfold h wrBits
      omega
    have lx : h+2≤x.log2 := (size_room hk).trans lo
    have px : x≠0 := by intro e;rw [e] at lx;change h+2≤0 at lx;omega
    have low := (Nat.le_log2 px).mp lx
    have maxd : (wr P Q).natDegree≤2*(13*k) := by
      rw [two_mul]
      exact (wr_degree _ _).trans (Nat.add_le_add p.deg q.deg)
    have r := far_larger pos maxd le low (wr_size p q)
    exact Int.natAbs_pos.mp (Nat.zero_le _ |>.trans_lt r)
  · have eq := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (by omega :
      (wr P Q).natDegree≤0))
    intro zero
    rw [eq,eval_C] at zero
    exact ne (eq.trans (by rw [zero,map_zero]))

end Window.Slots
