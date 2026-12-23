import List16
import List18
import List20

namespace Window.Address
open Window.K Window.Warning Window.EvenRoot

-- k blocks of size u already give u^k possible subsets.
theorem sets {k u n : ℕ} (p : 0<u) (fit : k*u≤n) :
    u^k≤n.choose k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul] at fit
    cases n with
    | zero => omega
    | succ n =>
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
      rw [←Nat.add_one_mul_choose_eq,pow_succ,mul_assoc,mul_comm u (k+1),mul_comm (u^k)]
      exact Nat.mul_le_mul (by rw [Nat.succ_mul];exact fit) (ih (n:=n) (by omega))

theorem row_upper {n k b : ℕ} (p : 0<k) (h : ways n k=2^b) :
    n<2^(b/k+1+k.log2+1) := by
  have l : k*2^(b/k+1)≤2^(b/k+1+k.log2+1) := by
    rw [Nat.add_assoc (b/k+1),pow_add 2 (b/k+1),mul_comm k]
    exact Nat.mul_le_mul_left _ (Nat.le_of_lt Nat.lt_log2_self)
  by_contra! big
  have low := sets (Nat.two_pow_pos _) (l.trans big)
  have top : n.choose k≤ways n k := by
    rw [formula]
    exact Finset.single_le_sum (f:=fun i => n.choose i) (fun i _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_self _))
  rw [h] at top
  rw [←pow_mul] at low
  have u := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (low.trans top)
  have v := Nat.lt_mul_div_succ b p
  rw [mul_comm] at v
  omega

def cost16 (b : ℕ) := max 7 (b/16+2)
def cost18 (b : ℕ) := max 11 (b/18+8)
def cost20 (b : ℕ) := max 9 (b/20+7)

theorem faster16 {n b : ℕ} (h : Late n 16 b) :
    out16 (cost16 b) (fromRoot 8 30 8 b)=n := by
  have p := depth_min h
  have low := row_upper (by decide) h.2.2
  have e : b/16+1+Nat.log2 16+1≤cost16 b+4 := by
    rw [show Nat.log2 16=4 by decide];unfold cost16;omega
  rw [recover16 (d:=cost16 b) h (le_max_left _ _) (by unfold cost16;omega),
    Nat.mod_eq_of_lt (low.trans_le (Nat.pow_le_pow_right (by decide) e))]

theorem faster18 {n b : ℕ} (h : Late n 18 b) :
    out18 (cost18 b) (fromRoot 9 11 8 b)=n := by
  have p := depth_min h
  have low := row_upper (by decide) h.2.2
  have e : b/18+1+Nat.log2 18+1≤cost18 b-2 := by
    rw [show Nat.log2 18=4 by decide];unfold cost18;omega
  rw [recover18 (d:=cost18 b) h (le_max_left _ _) (by unfold cost18;omega),
    Nat.mod_eq_of_lt (low.trans_le (Nat.pow_le_pow_right (by decide) e))]

theorem faster20 {n b : ℕ} (h : Late n 20 b) :
    out20 (cost20 b) (fromRoot 10 27 7 b)=n := by
  have p := depth_min h
  have low := row_upper (by decide) h.2.2
  have e : b/20+1+Nat.log2 20+1≤cost20 b-1 := by
    rw [show Nat.log2 20=4 by decide];unfold cost20;omega
  rw [recover20 (d:=cost20 b) h (le_max_left _ _) (by unfold cost20;omega),
    Nat.mod_eq_of_lt (low.trans_le (Nat.pow_le_pow_right (by decide) e))]

end Window.Address
