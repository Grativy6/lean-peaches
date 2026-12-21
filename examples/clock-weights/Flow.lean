import Pattern

noncomputable section
namespace Flow
open Pattern Finset

structure Law (w : Rates) : Prop where
  start : w 0 0 = 1
  nonneg : ∀ n r, r≤n → 0 ≤ w n r
  balance : conserves (cell w)

/-- No monolithic total is assumed after the first turn. -/
def mass (w : Rates) (n : ℕ) :=
  ∑ r ∈ range (n+1), (size r:ℝ)*w n r

variable {w : Rates}

theorem split (h : Law w) : step w := (transport w).mp h.balance

theorem old_shrinks (h : Law w) {n r} (le : r≤n) : w (n+1) r ≤ w n r := by
  rw [split h n r le]
  exact le_add_of_nonneg_right (h.nonneg _ _ le_rfl)

theorem total_one (h : Law w) (n : ℕ) : mass w n=1 := by
  induction n with
  | zero => simp [mass,size,h.start]
  | succ n ih =>
    have prev : mass w n =
        (∑ r ∈ range (n+1), (size r:ℝ)*w (n+1) r) +
        (∑ r ∈ range (n+1), (size r:ℝ)*w (n+1) (n+1)) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro r p
      rw [split h n r (Nat.le_of_lt_succ (mem_range.mp p)),mul_add]
    rw [← sum_mul,← Nat.cast_sum,total] at prev
    rw [mass,sum_range_succ,size,← prev,ih]

/-- Equal withdrawals freeze every difference between old weights. -/
theorem invariant (h : Law w) {r s m} (p : r≤m) (q : s≤m)
    {n} (l : m≤n) : w n r - w n s = w m r - w m s := by
  induction n, l using Nat.le_induction with
  | base => rfl
  | succ n l ih =>
    rw [← ih,split h n r (p.trans l),split h n s (q.trans l)]
    ring

/-- The fair reference and its geometric identity. -/
def fair (n : ℕ) : ℝ := (1/2:ℝ)^n

theorem pos (n) : 0 < fair n := by unfold fair; positivity

theorem half (n) : fair (n+1)+fair (n+1)=fair n := by
  simp only [fair,pow_succ]
  ring

theorem inverse (n) : (2:ℝ)^n*fair n=1 := by
  rw [fair,← mul_pow]
  norm_num

theorem fair_law : Law (fun n _ => fair n) := by
  refine ⟨by simp [fair],fun n _ _ => (pos n).le,(transport _).mpr ?_⟩
  exact fun n _ _ => (half n).symm

theorem size_pos (r : ℕ) : 0 < (size r:ℝ) := by
  cases r <;> simp [size]

/-- After a last change at r there are size r masks in that row. -/
theorem row_mass (w : Rates) (n r : ℕ) :
    (∑ f ∈ range (r+1), cell w n r f) = (size r:ℝ)*w n r := by
  simp only [cell]
  rw [← sum_mul,← Nat.cast_sum,rows]

/-- Mass on the new row distributes uniformly over possible parents. -/
theorem backward (h : Law w) (n r : ℕ) (l : r≤n) :
    w n r = w (n+1) r + fair n * ((size (n+1):ℝ)*w (n+1) (n+1)) := by
  rw [split h _ _ l,size,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc,mul_comm (fair n),inverse,one_mul]

end Flow
