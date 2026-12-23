import RoomBound
noncomputable section
namespace Window.High
open Finset Window.Block Window.K Window.Warning

variable {x : ℕ}

theorem eleven_size : allowance 3 2=11 ∧ Nat.lcmUpto 11=27720 := by decide +kernel

def testEleven (x : ℕ) := 2^22∣(along (8*x-1) 11).2

instance (x : ℕ) : Decidable (testEleven x) := by unfold testEleven;infer_instance

set_option maxRecDepth 8000
set_option maxHeartbeats 8000000

-- Independent of the divisor test. Enumerate only odd multipliers in the size range.
theorem eleven_scan : ∀ i : Fin 55, ∀ j : Fin 64,
    let x := 2*(64*i.val+j.val)+1
    x ≤ 6930 → testEleven x → x=3 ∨ x=4067 ∨ x=4099 := by
  decide +kernel

theorem eleven_exact (x : ℕ) : Qualifies 3 2 x ↔ x=3 ∨ x=4067 ∨ x=4099 := by
  rw [Qualifies,eleven_size.1,eleven_size.2,
    show ways (row 3 x) 11=(along (8*x-1) 11).2 by rw [along_exact];rfl]
  constructor
  · rintro ⟨a,b,c⟩
    obtain ⟨r,rfl⟩ := a
    have h := eleven_scan ⟨r/64,by omega⟩ ⟨r%64,by omega⟩
    simp only [Nat.div_add_mod] at h
    exact h (by omega) c
  · rintro (rfl|rfl|rfl) <;> decide +kernel

theorem eleven_wrong :
    (along 32535 11).2.trailingZeros=22 ∧ (along 32791 11).2.trailingZeros=25 ∧
    ¬32536∣Nat.lcmUpto 11 ∧ ¬32792∣Nat.lcmUpto 11 ∧
    ¬((along 32535 11).2=2^((along 32535 11).2).log2) ∧
    ¬((along 32791 11).2=2^((along 32791 11).2).log2) := by
  decide +kernel

theorem eleven_strict (h : Qualifies 3 2 x)
    (low : 2^3*x≤Nat.lcmUpto (allowance 3 2)) : x=3 := by
  have := (eleven_exact x).mp h
  rw [eleven_size.1,eleven_size.2] at low
  omega

end Window.High
