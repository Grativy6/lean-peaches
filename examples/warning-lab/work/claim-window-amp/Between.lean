import Quotes

namespace Window.Amp
open Window.K Window.Warning Window.Center

-- The residual count after the first Pascal step is another partial
-- sum with the allowance lowered by two.
theorem remainder_row (n j : ℕ) :
    ways n (j+2)=top (j+2) (n+1)+ways n j := by
  rw [top_eq,Nat.choose_succ_succ',bump,bump]
  omega

theorem between {k n : ℕ} (lo : 2≤k) (far : 3*k<n) :
    top k (n+1)<ways n k ∧ ways n k<top k (n+2) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le lo
  rw [add_comm 2] at *
  constructor
  · rw [remainder_row]
    have := positive n j
    omega
  · have h := less_twice (by omega : 3*(j+1)≤n+1) (by omega : 0<j+1)
      (true_near n (j+1) (by omega) (by omega))
    rw [top_eq] at h
    rw [bump,top_eq,Nat.choose_succ_succ' (n+1) (j+1),
      Nat.choose_succ_succ' n j,Nat.choose_succ_succ' n (j+1)]
    omega

def Bracket (k x n : ℕ) := top k (n+1)<x ∧ x<top k (n+2)

theorem rank_rule {k x n : ℕ} (br : Bracket k x n) (m : ℕ) :
    top k m ≤ x ↔ m≤n+1 := by
  obtain ⟨l,u⟩ := br
  rw [top_eq] at l u ⊢
  exact ⟨fun h => le_of_not_gt fun e =>
    u.not_ge ((Nat.choose_le_choose k (by omega : n+2≤m)).trans h),
    fun le => (Nat.choose_le_choose k le).trans l.le⟩

theorem single {k x n m : ℕ} (a : Bracket k x n) (b : Bracket k x m) : n=m := by
  have p := (rank_rule a _).mp b.1.le
  have q := (rank_rule b _).mp a.1.le
  omega

-- Each decision fixes one digit of the largest lower index. The
-- comparisons involve single binomial coefficients.
def locate (k x : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | t+1, a =>
    let mid := a+2^t
    locate k x t (if top k mid≤x then mid else a)

theorem locate_ok {k x n : ℕ} (br : Bracket k x n) (d a : ℕ)
    (lo : a≤n+1) (hi : n+1<a+2^d) : locate k x d a=n+1 := by
  induction d generalizing a with
  | zero => rw [locate];omega
  | succ d ih =>
    rw [locate]
    dsimp only
    rw [pow_succ] at hi
    split
    · rename_i h
      exact ih _ ((rank_rule br _).mp h) (by omega)
    · rename_i h
      exact ih _ lo (lt_of_not_ge (mt (rank_rule br _).mpr h))

theorem one_side (k n : ℕ) (hk : 0<k) : n+1 ≤ ways n k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : k=0
    · rw [e,one_count]
    rw [increment]
    exact (ih (by omega)).trans (Nat.le_add_right _ _)

def position (k b : ℕ) := locate k (2^b) (b+1) 0 - 1

theorem unique_row {k n b : ℕ} (lo : 2≤k) (late : 2*k+1<n)
    (e : ways n k=2^b) : Bracket k (2^b) n ∧ position k b=n := by
  have far := (after_halfway k n (by omega) ((power_iff _ _).mpr ⟨by omega,b,e⟩)).resolve_left
    (by omega)
  have br : Bracket k (2^b) n := by rw [← e];exact between lo (by omega)
  have le := one_side k n (by omega)
  rw [e] at le
  have p := Nat.two_pow_pos b
  refine ⟨br,?_⟩
  rw [position,locate_ok br _ _ (by omega) (by rw [pow_succ];omega),Nat.add_sub_cancel]

end Window.Amp
