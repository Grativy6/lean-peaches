import Consecutive
import LcmBand

namespace Window.Amp
open Window.Block

-- Move the two endpoints of a block outward from its centre.
-- The two growth factors multiply to at least four when their
-- denominator sum is at most twice the common excess.
theorem pair_product (x y u : ℕ) (wide : x+y≤2*u) :
    4*x*y ≤ (x+u)*(y+u) := by
  have v := Nat.mul_le_mul_right (2*u+3*(x+y)) wide
  nlinarith [sq_nonneg ((x:ℤ)-y)]

def reach (n k t : ℕ) := (n+t).choose (k+t)

theorem reach_step (n k t : ℕ) (hk : k≤n) :
    (k+t+1)*reach n k (t+1)=(k+t+1+(n-k))*reach n k t := by
  unfold reach
  rw [←Nat.add_assoc,←Nat.add_assoc,mul_comm,←Nat.add_one_mul_choose_eq,
    show n+t+1=k+t+1+(n-k) by omega]

theorem around (n k t : ℕ) (lo : 3*k<n) (le : t≤k) :
    4^t*reach n k (k-t) ≤ reach n k (k+t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    let a := k-(t+1)
    let b := k+t
    have m := pair_product (k+a+1) (k+b+1) (n-k) (by unfold a b;omega)
    have left := reach_step n k a (by omega)
    have right := reach_step n k b (by omega)
    have less : 4^t*reach n k (a+1)≤reach n k b := by
      rw [show a+1=k-t by unfold a;omega]
      exact ih (by omega)
    rw [pow_succ,show k+(t+1)=b+1 by unfold b;omega]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (k+a+1)*(k+b+1) by positivity)
    calc
      _ = 4*(k+a+1)*(k+b+1)*(4^t*reach n k a) := by unfold a;ring
      _ ≤ (k+a+1+(n-k))*(k+b+1+(n-k))*(4^t*reach n k a) := Nat.mul_le_mul_right _ m
      _ = (k+b+1+(n-k))*(k+a+1)*(4^t*reach n k (a+1)) := by
        rw [mul_assoc _ (k+a+1),mul_left_comm (k+a+1),left]
        ring
      _ ≤ (k+b+1+(n-k))*(k+a+1)*reach n k b := Nat.mul_le_mul_left _ less
      _ = _ := by rw [mul_assoc (k+a+1),right];ring

theorem grow_twice (n k : ℕ) (lo : 3*k<n) :
    4^k*n.choose k ≤ (n+2*k).choose (3*k) := by
  simpa [reach,two_mul,show 3*k=k+(k+k) by omega] using around n k k lo le_rfl

theorem lcm_room (k : ℕ) : Nat.lcmUpto k ≤ 4^k := by
  by_cases small : k<3
  · interval_cases k <;> decide +kernel
  have h := lcm_band k (by omega)
  omega

theorem sufficient_mass (n k : ℕ) (lo : 3*k<n) :
    Nat.lcmUpto k * top k n ≤ mass (n+2*k) (3*k) := by
  rw [top_eq,mass,show n+2*k-3*k=n-k by omega]
  exact ((Nat.mul_le_mul_right _ (lcm_room k)).trans (grow_twice _ _ lo)).trans
    (Nat.le_mul_of_pos_left _ (by omega))

end Window.Amp
