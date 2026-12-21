import Observable

/- Follow a cohort from n gaps to a deadline H. Classify histories
   according to whether they change at least once after n. -/
noncomputable section
namespace FollowUp
open Pattern Flow Settlement Moving Finset
variable {w : Rates} {n H : ℕ}

def held (w : Rates) (n H : ℕ) := ∑ r ∈ range (n+1), observe w H r
def changed (w : Rates) (n H : ℕ) := 1-held w n H

theorem at_start (h : Law w) (n) : held w n n = 1 := total_one h n

theorem bounded (h : Law w) (l : n≤H) :
    0≤held w n H ∧ held w n H≤1 := by
  constructor
  · exact sum_nonneg (fun i p =>
      mul_nonneg (size_pos i).le (h.nonneg _ _ (by have := mem_range.mp p; omega)))
  · conv => rhs; rw [← total_one h n]
    refine sum_le_sum ?_
    intro i p
    exact mul_le_mul_of_nonneg_left (decreases h (Nat.le_of_lt_succ (mem_range.mp p)) l)
      (size_pos _).le

/-- For each old mask the same amount is released between now
    and any later deadline. The amount can be zero. -/
theorem equal_release (h : Law w) (l : n≤H) {r} (le : r≤n) :
    w n r-w H r = fair n * changed w n H := by
  have v : changed w n H = (2:ℝ)^n * (w n r-w H r) := by
    rw [changed,← at_start h n,held,held,← sum_sub_distrib,
      ← Nat.cast_ofNat (R:=ℝ) (n:=2),← Nat.cast_pow,← total,Nat.cast_sum,sum_mul]
    refine sum_congr rfl ?_
    intro i p
    have g := invariant h (Nat.le_of_lt_succ (mem_range.mp p)) le l
    rw [observe,observe,← mul_sub,show w n i-w H i=w n r-w H r by linarith]
  rw [v,← mul_assoc,mul_comm (fair n),Flow.inverse,one_mul]

/-- The exact decomposition, before any normalization or division. -/
theorem disintegrate (h : Law w) (l : n≤H) {r} (le : r≤n) (f : ℕ) :
    cell w n r f = cell w H r f +
      changed w n H * ((ways r f:ℝ)/2^n) := by
  have v := equal_release h l le
  rw [cell,cell,show w n r = w H r + fair n * changed w n H by linarith]
  rw [fair,div_pow,one_pow]
  ring

/-- Conditional on at least one later change, the earlier clock pair
    has a unique law. No independence assumption or infinite limit. -/
theorem conditional (h : Law w) (l : n≤H) (p : 0<changed w n H)
    {r} (le : r≤n) (f : ℕ) :
    (cell w n r f - cell w H r f) / changed w n H = (ways r f:ℝ)/2^n := by
  rw [disintegrate h l le,add_sub_cancel_left]
  exact mul_div_cancel_left₀ _ p.ne'

/-- Any observed clock satisfying the local rules has this conditional
    law. held is computed directly from the old rows at the deadline. -/
theorem from_clocks {M : Clock} (p : Observable.Rule M) (l : n≤H)
    (visible : 0 < 1 - ∑ r ∈ range (n+1), ∑ f ∈ range (r+1), M H r f)
    {r} (le : r≤n) (f : ℕ) :
    (M n r f - M H r f) / (1 - ∑ i ∈ range (n+1), ∑ j ∈ range (i+1), M H i j) =
    (ways r f:ℝ)/2^n := by
  have v := Observable.represent p.support p.local_balance
  have q : (∑ i ∈ range (n+1), ∑ j ∈ range (i+1), M H i j) = held (rates M) n H := by
    refine sum_congr rfl ?_
    intro i a
    have b := mem_range.mp a
    rw [observe,← row_mass]
    exact sum_congr rfl (fun j _ => v H i j (by omega))
  rw [q] at visible
  rw [q,v n _ _ le,v H _ _ (le.trans l)]
  exact conditional (Observable.recover p) l visible le _

theorem seventeen (h : Law w) {H : ℕ} (l : 16≤H) (p : 0<changed w 16 H)
    {r} (a : r≤16) (f : ℕ) :
    (cell w 16 r f-cell w H r f)/changed w 16 H=(ways r f:ℝ)/65536 := by
  rw [conditional h l p a]
  norm_num

end FollowUp
