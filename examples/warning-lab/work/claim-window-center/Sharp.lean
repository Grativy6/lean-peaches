import AfterHalfway

namespace Window.Center
open Window.Warning

-- The constant is optimal in this form, keeping slope one in k.
def Spacing (c : ℕ) : Prop :=
  ∀ k n : ℕ, 0 < k → 2*k+1 < n → Extra n k → 2*k+1 + (k+c) ≤ n

theorem best_offset (c : ℕ) : Spacing c ↔ c ≤ 3 := by
  constructor
  · intro h
    have u := h 1 7 (by decide) (by decide) first_possible_is_real
    omega
  · intro cap k n pos later hit
    have h := after_halfway k n pos hit
    omega

-- A decision procedure for every later hit can start this far out.
theorem new_start (k n : ℕ) (pos : 0 < k) :
    Extra n k ↔ n = 2*k+1 ∨ (3*k+4 ≤ n ∧ Extra n k) := by
  constructor
  · intro hit
    rcases after_halfway _ _ pos hit with e|h
    · exact Or.inl e
    · exact Or.inr ⟨by omega,hit⟩
  · rintro (rfl|h)
    · exact halfway k
    · exact h.2

-- Independent of any chosen upper bound on n.
theorem row_view (n k : ℕ) (pos : 0 < k) (in_band : n ≤ 3*(k+1)) :
    Extra n k ↔ n % 2 = 1 ∧ k = n/2 := by
  rw [band_iff k n pos in_band]
  omega

-- Zero is genuinely exceptional. At that allowance every positive
-- number of runs needs a warning, including the intervening rows.
theorem zero_control : Extra 2 0 ∧ 2 ≠ 2*0+1 ∧ 2 ≤ 3*(0+1) :=
  ⟨(zero_iff _).mpr (by decide), by decide, by decide⟩

end Window.Center
