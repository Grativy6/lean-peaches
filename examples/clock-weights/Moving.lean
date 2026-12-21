import Settlement

/- No restriction on short delays. A previously reached row
   eventually carries arbitrarily little mass if no history stops there
   with positive weight. Only weights are discussed, never permission. -/
noncomputable section
namespace Moving
open Pattern Flow Settlement Finset
variable {w : Rates}

def fades (w : Rates) (r : ℕ) := ∀ ε : ℝ, 0<ε → ∃ n, r≤n ∧ w n r<ε
def live (w : Rates) := ∀ r, fades w r

theorem decreases (h : Law w) {r m n} (p : r≤m) (l : m≤n) : w n r ≤ w m r := by
  induction n,l using Nat.le_induction with
  | base => exact le_rfl
  | succ n v ih => exact (old_shrinks h (p.trans v)).trans ih

theorem later (h : Law w) {r} (f : fades w r) (m : ℕ) {ε : ℝ} (pos : 0<ε) :
    ∃ n, m≤n ∧ r≤n ∧ w n r<ε := by
  obtain ⟨t,u,v⟩ := f ε pos
  exact ⟨max m t,le_max_left _ _,by omega,
    lt_of_le_of_lt (decreases h u (le_max_right _ _)) v⟩

theorem whole_row {r} :
    fades w r ↔ ∀ ε : ℝ, 0<ε → ∃ n, r≤n ∧ observe w n r<ε := by
  have z := size_pos r
  constructor
  · intro f ε p
    obtain ⟨n,u,g⟩ := f _ (div_pos p z)
    exact ⟨n,u,by rw [observe,mul_comm];exact (lt_div_iff₀ z).mp g⟩
  intro f ε p
  obtain ⟨n,u,g⟩ := f _ (mul_pos z p)
  exact ⟨n,u,(mul_lt_mul_iff_right₀ z).mp g⟩

/-- Every row that eventually empties has the least per-pattern
    weight on every horizon at which it appears. -/
theorem least (h : Law w) {r s m} (f : fades w r) (p : r≤m) (q : s≤m) :
    w m r ≤ w m s := by
  by_contra! g
  obtain ⟨n,l,_,v⟩ := later h f m (sub_pos.mpr g)
  have e := invariant h p q l
  linarith [h.nonneg n s (q.trans l)]

theorem tie (h : Law w) {r s m} (f : fades w r) (g : fades w s) (p : r≤m) (q : s≤m) :
    w m r=w m s := le_antisymm (least h f p q) (least h g q p)

theorem uniform (h : Law w) (f : live w) (n r : ℕ) (l : r≤n) :
    w n r = fair n := by
  have sumEq : mass w n = (2:ℝ)^n*w n r := by
    rw [mass,← Nat.cast_ofNat (R:=ℝ) (n:=2),← Nat.cast_pow,← total, Nat.cast_sum,sum_mul]
    exact sum_congr rfl (fun i p => by
      rw [tie h (f i) (f r) (Nat.le_of_lt_succ (mem_range.mp p)) l])
  have e : (2:ℝ)^n*w n r=(2:ℝ)^n*fair n :=
    sumEq.symm.trans ((total_one h n).trans (Flow.inverse n).symm)
  exact mul_left_cancel₀ (by positivity) e

theorem small (r : ℕ) {ε : ℝ} (p : 0<ε) : ∃ n, r≤n ∧ fair n < ε := by
  obtain ⟨n,l⟩ := exists_pow_lt_of_lt_one p (show (1/2:ℝ)<1 by norm_num)
  exact ⟨r+n,by omega,lt_of_le_of_lt
    (pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/2) (by norm_num) (by omega : n≤r+n)) l⟩

theorem exact_law (h : Law w) :
    live w ↔ ∀ n r, r≤n → w n r = fair n := by
  refine ⟨uniform h,?_⟩
  intro equal r ε p
  obtain ⟨n,l,u⟩ := small r p
  exact ⟨n,l,by rwa [equal n r l]⟩

theorem unique (h : Law w) (f : live w) (n r a : ℕ) (p : r≤n) :
    cell w n r a = (ways r a:ℝ) / 2^n := by
  rw [cell,uniform h f n r p,fair,div_pow,one_pow,mul_one_div]

theorem equal_continuations (h : Law w) (f : live w) (n r : ℕ) (p : r≤n) :
    w (n+1) r=w (n+1) (n+1) :=
  tie h (f r) (f (n+1)) (by omega) le_rfl

end Moving
