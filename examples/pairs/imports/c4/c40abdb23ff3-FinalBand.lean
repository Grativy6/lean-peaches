import BeyondBand
import LightBudget

namespace Beyond
open Window.K Window.Warning

theorem small {k n : ℕ} (p : 2≤k) (b : k<958) (lo : 2*k+1<n) (hi : n≤endRow k) :
    ¬Extra n k := by
  intro hit
  obtain ⟨_,j,v⟩ := (power_iff n k).mp hit
  apply no_power (thirty p b lo _) j v
  unfold endRow extra at hi
  unfold limit
  omega

theorem full {k n : ℕ} (p : 2≤k) (hi : n≤endRow k) :
    Extra n k ↔ n=2*k+1 := by
  constructor
  · intro hit
    rcases eq_or_lt_of_le (lower_half n k hit) with eq|lo
    · exact eq.symm
    by_cases h : 958≤k
    · exact (large h lo hi hit).elim
    exact (small p (by omega) lo hi hit).elim
  rintro rfl
  exact halfway k

theorem all_counts {k n : ℕ} (p : 2≤k) (hi : n≤endRow k) :
    (∃ b,ways n k=2^b) ↔ (n≤k ∨ n=2*k+1) := by
  by_cases l : n≤k
  · exact iff_of_true ⟨n,saturated n k l⟩ (.inl l)
  have e := full p hi
  rw [power_iff,and_iff_right (by omega : k<n)] at e
  rwa [or_iff_right l]

theorem geometry (k n : ℕ) (h : 2≤k) :
    n ≤ endRow k ↔ 18*n ≤ 55*k+248 ∨ 14*n+20 ≤ 43*k := by
  unfold endRow extra
  omega

def safe (b : ℕ) := ∀ k n,2≤k → n ≤ 3*k+b+extra k → (Extra n k ↔ n=2*k+1)
theorem price (b : ℕ) : safe b ↔ b≤13 := by
  constructor
  · intro ok
    by_contra! bad
    have t := (ok 3 23 (by decide) (by omega)).mp ((three_iff 23).mpr (.inr rfl))
    omega
  · intro h k n p bound
    exact full p (by unfold endRow;omega)

theorem line (c : ℕ) :
    (∀ k n,2≤k → 18*n ≤ 55*k+c → (Extra n k ↔ n=2*k+1)) ↔ c≤248 := by
  constructor
  · intro ok
    by_contra! small
    have t := (ok 3 23 (by decide) (by omega)).mp ((three_iff 23).mpr (.inr rfl))
    omega
  · intro h k n p bound
    exact full p ((geometry _ _ p).mpr (.inl (by omega)))

theorem later {k n : ℕ} (p : 2≤k) (hit : Extra n k) (ne : n≠2*k+1) :
    55*k+248 < 18*n ∧ 43*k < 14*n+20 := by
  have no : ¬ n≤endRow k := fun h => ne ((full p h).mp hit)
  rw [geometry _ _ p] at no
  omega

end Beyond
