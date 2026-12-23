import LevelSum

noncomputable section
namespace Stripes.Density
open Window.Settling Stripes.Parity

/-- This symbol is defined directly from the degree and the number
    of samples. Its lower bound and height need no series calculation. -/
def symbol (k a d : ℕ) := size k a d + 1 - samples k a d

theorem symbol_eq {k a d : ℕ} (lo : a < 2^d) :
    symbol k a d + samples k a d = size k a d + 1 := by
  have h := floor_any (k:=k) lo
  unfold symbol samples
  split <;> omega

theorem symbol_zero {k a d : ℕ} (lo : a < 2^d) :
    symbol k a d = 0 ↔ weak k a d := by
  have h := expanded (k:=k) lo
  unfold symbol samples weak
  split <;> omega

theorem symbol_balance (k : ℕ) {a d : ℕ} (lo : a < 2^d) :
    size k a d + symbol k a (d+1) + symbol k (a+2^d) (d+1) =
    size k a (d+1) + size k (a+2^d) (d+1) + 1 + symbol k a d := by
  have main := symbol_eq (k:=k) lo
  have l := symbol_eq (k:=k) (by rw [pow_succ];omega : a < 2^(d+1))
  have r := symbol_eq (k:=k) (by rw [pow_succ];omega : a+2^d < 2^(d+1))
  rw [split_samples] at main
  omega

theorem inherited_bound {k a d h : ℕ} (lo : a < 2^h) (large : 4 ≤ h)
    (later : h ≤ d) :
    surplus k a d ≤ h ∧ price k a d ≤ vf k+d*h := by
  induction d,later using Nat.le_induction with
  | base =>
    have t : tri h ≤ h*h := by
      unfold tri
      have : h*(h+1) ≤ 2*(h*h) := by nlinarith
      omega
    obtain ⟨s,p⟩ := growth k lo
    exact ⟨s,by omega⟩
  | succ n higher ih =>
    have low := lo.trans_le (Nat.pow_le_pow_right (by decide) higher)
    have h := keep_left k low (large.trans higher)
    rw [Nat.succ_mul]
    omega

theorem symbol_small {k a d : ℕ} (lo : a < 2^d) (zero : symbol k a d=0) :
    a ≤ k ∧ a ≤ d*(Nat.log 2 a+1) := by
  have bad := (symbol_zero lo).mp zero
  refine ⟨bad.1,?_⟩
  by_cases z : a=0
  · simp [z]
  let h := Nat.log 2 a + 1
  have short : a < 2^h := Nat.lt_pow_succ_log_self (by decide) _
  have hd : h ≤ d := Nat.log_lt_of_lt_pow z lo
  by_cases big : 4 ≤ h
  · have bound := (inherited_bound (k:=k) short big hd).2
    rw [charge lo bad] at bound
    exact Nat.le_of_add_le_add_left bound
  · change a ≤ d*h
    have pos : 0 < h := Nat.succ_pos _
    rcases (show h=1 ∨ h=2 ∨ h=3 by omega) with eq|eq|eq <;>
      rw [eq] at short hd ⊢ <;> omega

/-- The remaining conditions involve only the indicated finite ranges
    of depth and address. They are not assumed to have run in the kernel. -/
structure LocalChecks (k : ℕ) : Prop where
  shallow : ∀ a d : ℕ, a < 2^d → d < 6 →
    1 + symbol k a d = symbol k a (d+1) + symbol k (a+2^d) (d+1)
  triple : ∀ a d : ℕ, a < 2^d → a < 2^72 → d < 80 → symbol k a d = 3 →
    0 < symbol k a (d+1) ∧ 0 < symbol k (a+2^d) (d+1)
  terminal : ∀ a : ℕ, a < 2^72 → symbol k a 80 ≤ 2

theorem evidence {k : ℕ} (check : LocalChecks k) :
    Evidence (cleared k) k (symbol k) := by
  refine ⟨(symbol_zero (by decide : 0 < 2^0)).mpr ⟨Nat.zero_le k,(root_values k).1⟩,
    fun _ _ low => symbol_balance k low,fun _ _ low => symbol_small low,
    check.shallow,check.triple,check.terminal⟩

end Stripes.Density
