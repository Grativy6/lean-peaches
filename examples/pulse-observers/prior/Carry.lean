import EnergyChecks
import Mathlib.Algebra.Order.Floor.Ring

/- One terminal price, identical externally funded pulses, lossless reserve,
   and every affordable whole unit issued. No empirical input here. -/
noncomputable section
namespace Carry
open Ledger Octagon ClosingRing

def reserve (b x : ℝ) : ℕ → ℝ
  | 0 => x
  | n+1 => Int.fract (reserve b x n + b)

def paid (b x : ℝ) (n : ℕ) : ℤ := ⌊reserve b x n + b⌋

def total (b : ℝ) (n : ℕ) : ℤ := ⌊(n:ℝ)*b⌋

theorem step (b x : ℝ) (n : ℕ) :
    (paid b x n : ℝ) + reserve b x (n+1) = reserve b x n + b :=
  Int.floor_add_fract _

theorem small (b x : ℝ) (n : ℕ) : 0 ≤ reserve b x (n+1) ∧ reserve b x (n+1) < 1 :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem formula {b x : ℝ} (lo : 0 ≤ x) (hi : x < 1) (n : ℕ) :
    reserve b x n = Int.fract (x + n*b) := by
  induction n with
  | zero => simp [reserve,Int.fract_eq_self.mpr ⟨lo,hi⟩]
  | succ n ih =>
    rw [reserve,ih,Int.fract_fract_add,Nat.cast_succ]
    congr 1
    ring

theorem empty_start (b : ℝ) (n : ℕ) : reserve b 0 n = Int.fract (n*b) := by
  simpa using (formula (b:=b) le_rfl zero_lt_one n)

theorem account (b : ℝ) (n : ℕ) :
    (total b n : ℝ) + reserve b 0 n = (n:ℝ)*b := by
  rw [empty_start]
  exact Int.floor_add_fract _

theorem receipts (b : ℝ) (n : ℕ) : paid b 0 n = total b (n+1) - total b n := by
  have h := account b (n+1)
  rw [Nat.cast_succ] at h
  have e : (paid b 0 n:ℝ) = (total b (n+1):ℝ) - (total b n:ℝ) := by
    linarith [account b n,step b 0 n]
  exact_mod_cast e

/-- Even a deliberately chosen initial balance cannot change the return test. -/
theorem return_iff {b x : ℝ} (lo : 0 ≤ x) (hi : x < 1) (n : ℕ) :
    reserve b x n = x ↔ ∃ j : ℤ, (n:ℝ)*b = j := by
  rw [formula lo hi, Int.fract_eq_iff]
  simp [lo,hi]

theorem ever_iff {b x : ℝ} (lo : 0 ≤ x) (hi : x < 1) :
    (∃ n : ℕ, 0<n ∧ reserve b x n = x) ↔ ∃ r : ℚ, b=(r:ℝ) := by
  rw [← closure_iff]
  simp only [closes,return_iff lo hi]

/-- Joint return means both records come back on the *same* pulse. -/
theorem together {q x : ℝ} (a : 0<q) (b : q<1) (lo : 0 ≤ x) (hi : x<1) :
    (∃ n : ℕ, 0<n ∧ reserve (bank q) x n = x ∧
        ∃ w : ℤ, (n:ℝ)*turn q = w) ↔ q = oct := by
  constructor
  · rintro ⟨n,hn,back,w,h⟩
    exact (simultaneous a b).mp ⟨⟨n,hn,w,h⟩,⟨n,hn,(return_iff lo hi n).mp back⟩⟩
  · rintro rfl
    refine ⟨8, by decide, (return_iff lo hi 8).mpr ⟨8,?_⟩,1,?_⟩
    · rw [(full_iff a).mpr rfl]; norm_num
    · rw [one_eighth]; norm_num

theorem two_pulses {q : ℝ} (h : 0 < q) :
    1/q = (total (bank q) 2 : ℝ) + q + reserve (bank q) 0 2 := by
  have h₂ := account (bank q) 2
  push_cast at h₂
  have e : 2*bank q = 1/q - q := by
    unfold bank
    field_simp
  linarith

/-- The source has to regain what came out. With the source state and
    the reserve restored, all output and losses must be covered by input. -/
theorem cyclic_source {before after incoming output waste : ℝ}
    (ledger : before + incoming = after + output + waste)
    (closed : after = before) : incoming = output + waste := by linarith

theorem no_free_sequence {before after output waste : ℝ}
    (ledger : before + 0 = after + output + waste) (closed : after = before)
    (hw : 0 ≤ waste) : output ≤ 0 := by linarith

end Carry
