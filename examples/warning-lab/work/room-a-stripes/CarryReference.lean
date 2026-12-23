import CostShortcut
import DisjointReturns

noncomputable section
namespace Stripes.BorrowTime
open Center Density Frequency Finset Run Seeds Reentry Moments Window.Settling Lifted Reflection

variable {A a n b x y k l z e m q i j r u t C D W : ℕ} {β : ℤ}

/-- One calibrated representative per base and parity. -/
def probe (a r : ℕ) : ℕ :=
  if a=138 then (if r=0 then 946350310025294 else 1374718736209979)
  else if a=394 then (if r=0 then 1090213596224974 else 1230855450010555)
  else (if r=0 then 239853002527310 else 2081216043708475)

def fixedBorrows (a : ℕ) : ℕ := if a=138 then 4 else if a=394 then 0 else 5
def onset (a : ℕ) : ℕ := if a=394 then 46 else 41

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem measured (base : a=138 ∨ a=394 ∨ a=650) (bit : r < 2) :
    agrees a 46 r (probe a r) := by
  have pass : ticket (headAt a 46) (probe a r) 51 93 94 := by
    rcases base with rfl|rfl|rfl <;> interval_cases r <;> unfold ticket <;> decide +kernel
  refine ⟨?_,ticket_high pass⟩
  rcases base with rfl|rfl|rfl <;> interval_cases r <;> decide

theorem initial_pattern (base : a=138 ∨ a=394 ∨ a=650) (bit : r < 2) :
    ∀ i : Fin 47, probe a r%2^i.val < headAt a 46%2^i.val ↔
      (8 ≤ i.val ∧ i.val < 8+fixedBorrows a) ∨ onset a ≤ i.val := by
  rcases base with rfl|rfl|rfl <;> interval_cases r <;> decide +kernel

theorem common_low (base : a=138 ∨ a=394 ∨ a=650) (bit : r < 2)
    (old : 40 ≤ n) (one : agrees a n r x) (left : i ≤ n) (right : i ≤ 46) :
    x%2^i=probe a r%2^i := by
  have control := measured base bit
  rcases lt_trichotomy n 46 with lt|eq|gt
  · exact Deep.trim (by unfold shared;split_ifs <;> omega)
      (diverge base old bit lt one control).1
  · subst n
    have p : Prefix (headAt a 46) a 46 := ⟨by decide,base,rfl⟩
    have parity := parity_of_mod (by decide : 1 ≤ 19) (one.1.trans control.1.symm)
    have same := (p.dominant.precision parity (by decide : 1 ≤ 46)).mp
      ((control.2.sub one.2).of_le (by decide))
    exact Deep.trim right same
  exact Deep.trim (by unfold shared;split_ifs <;> omega)
    (diverge base (by decide) bit gt control one).1.symm

theorem address_low (a : ℕ) (old : 40 ≤ n) (lt : i ≤ n) :
    headAt a n%2^i=headAt a (max i 40)%2^i := by
  have le : max i 40 ≤ n := by omega
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) le
  have l := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 40 ≤ max i 40)
  have eq : headAt a n=headAt a (max i 40)+(2^n-2^max i 40) := by
    unfold headAt;omega
  have dv : 2^i ∣ 2^n-2^max i 40 := Nat.dvd_sub
    (pow_dvd_pow 2 lt) (pow_dvd_pow 2 (le_max_left _ _))
  rw [eq,Nat.add_mod,Nat.mod_eq_zero_of_dvd dv,Nat.add_zero,Nat.mod_mod]

theorem sample_range (p : Prefix A a n) (bit : r < 2)
    (one : agrees a n r x) (early : i ≤ n) (small : i ≤ 46) :
    x%2^i < A%2^i ↔ (8 ≤ i ∧ i < 8+fixedBorrows a) ∨ onset a ≤ i := by
  have addr : A%2^i=headAt a 46%2^i := by
    rw [p.eq,address_low _ p.old early,address_low _ (by decide : 40 ≤ 46) small]
  rw [common_low p.base bit p.old one early small,addr]
  exact initial_pattern p.base bit ⟨i,by omega⟩

end Stripes.BorrowTime
