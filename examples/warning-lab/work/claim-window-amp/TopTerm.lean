import UniformGap
namespace Window.Amp
open Window.K Window.Warning Window.Center

-- Compute just the outer term, even when n is very large.
def top (k n : ℕ) := n.descFactorial k / k.factorial

theorem top_eq (k n : ℕ) : top k n=n.choose k := by
  rw [top,Nat.descFactorial_eq_factorial_mul_choose,Nat.mul_div_cancel_left _ (Nat.factorial_pos k)]

theorem bump (n k : ℕ) : ways n (k+1)=ways n k + n.choose (k+1) := by
  rw [increment,standard_choose]

theorem outer (n k : ℕ) (hk : 0<k) : top k n < ways n k := by
  cases k with
  | zero => omega
  | succ j =>
    rw [bump,top_eq]
    have := positive n j
    omega

-- (n-j) C(n,j)=(j+1) C(n,j+1). Charge this inequality to
-- all the columns preceding the last term.
theorem weighted (n j : ℕ) :
    (n-j)*ways n j+(j+1) ≤ (j+1)*ways n (j+1) := by
  induction j with
  | zero => simp [zero_limit,one_count]
  | succ j ih =>
    have upper : (n-(j+1))*ways n j+(j+1) ≤ (j+1)*ways n (j+1) := by
      apply le_trans _ ih
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
    have move : (n-(j+1))*n.choose (j+1)=(j+1+1)*n.choose (j+1+1) := by
      rw [mul_comm,mul_comm (j+1+1),Nat.choose_succ_right_eq]
    rw [bump n (j+1),bump n j,Nat.mul_add,move]
    rw [bump n j] at upper
    have pos := positive n j
    nlinarith

def gap (k n : ℕ) := n+1-2*k
def Near (k n x : ℕ) := top k n<x ∧ gap k n*(x-top k n)<k*top k n
instance (k n x : ℕ) : Decidable (Near k n x) := by unfold Near;infer_instance

theorem true_near (n k : ℕ) (hk : 0<k) (past : 2*k≤n) :
    Near k n (ways n k) := by
  refine ⟨outer _ _ hk,?_⟩
  cases k with
  | zero => omega
  | succ j =>
    have h := weighted n j
    rw [show n-j=gap (j+1) n+(j+1) by unfold gap;omega, bump] at h
    rw [bump,top_eq,Nat.add_sub_cancel]
    nlinarith

theorem less_twice {k n x : ℕ} (past : 3*k≤n+1) (hk : 0<k) (h : Near k n x) :
    x<2*top k n := by
  have a : k≤gap k n := by unfold gap;omega
  have b := (Nat.mul_le_mul_right (x-top k n) a).trans_lt h.2
  have := Nat.lt_of_mul_lt_mul_left b
  have := h.1
  omega

def exponent (k n : ℕ) := (top k n).log2+1

theorem located {n k b : ℕ} (hk : 0<k) (far : 3*k≤n+1) (h : Near k n (2^b)) :
    b=exponent k n := by
  have non : top k n≠0 := by rw [top_eq];exact (Nat.choose_pos (by omega)).ne'
  have low := (Nat.log2_lt non).mpr h.1
  have high := less_twice far hk h
  have cap := Nat.mul_lt_mul_of_pos_left (Nat.lt_log2_self (n:=top k n)) (by decide : 0<2)
  rw [←pow_succ'] at cap
  have end' := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (high.trans cap)
  unfold exponent
  omega

end Window.Amp
