import FirstPrices

/-! Integer readings for the three classified spectra. The argument m is
general until we connect back to the experiments with k+2 visits. -/
namespace Seven
open Finset BinarySlices BinarySlices.Ticket

def left (m : ℕ) (i : Model) := if i = 0 then 1 else if i = 1 then m else 2*m
def right (m : ℕ) (i : Model) := 4*m+1-left m i
def holes (m : ℕ) (i : Model) : Finset ℕ := {left m i, right m i}
def full (m : ℕ) := range (4*m+2)
def row (m : ℕ) (i : Model) := full m \ holes m i

theorem bounds {m : ℕ} (hm : 2 ≤ m) (i : Model) :
    1 ≤ left m i ∧ left m i ≤ 2*m ∧ 2*m < right m i ∧ right m i ≤ 4*m ∧
    left m i + right m i = 4*m+1 := by
  unfold right left
  split_ifs <;> omega

theorem distinct {m : ℕ} (hm : 2 ≤ m) : Function.Injective (left m) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [left] at * <;> omega

theorem size {m : ℕ} (hm : 2 ≤ m) (i : Model) : (holes m i).card = 2 := by
  obtain ⟨_,a,b,_⟩ := bounds hm i
  exact card_pair (a.trans_lt b).ne

theorem subset {m : ℕ} (hm : 2 ≤ m) (i : Model) : holes m i ⊆ full m := by
  have h := bounds hm i
  intro x hx
  simp only [holes,mem_insert,mem_singleton] at hx
  rw [full,mem_range]
  omega

theorem present {x m : ℕ} {i : Model} :
    x ∈ row m i ↔ x ≤ 4*m+1 ∧ x ≠ left m i ∧ x ≠ right m i := by
  simp [row,holes,full,Nat.lt_succ_iff]

theorem sheet_eq (k : ℕ) (i : Model) : sheet k i = omitPair k (left (2^k) i) := by
  fin_cases i <;> simp [sheet,left,outside,center,quarter,pow_succ,mul_comm]

theorem actual (k x : ℕ) (i : Model) :
    x ∈ row (2^k) i ↔ (x:ℝ) ∈ sheet k i := by
  rw [sheet_eq,omitPair,mem_sdiff,present]
  have g : (x:ℝ) ∈ grid (BinarySlices.ceiling k) ↔ x ≤ BinarySlices.ceiling k := by
    simp [grid]
  rw [g]
  have e : BinarySlices.ceiling k = 4*2^k+1 := by
    rw [BinarySlices.ceiling,pow_add]
    ring
  simp [e,right]

theorem balance {m : ℕ} (hm : 2 ≤ m) (i : Model) (f : ℕ → ℕ) :
    (∑ x ∈ row m i, f x) + (f (left m i) + f (right m i)) = ∑ x ∈ full m, f x := by
  obtain ⟨_,a,b,_⟩ := bounds hm i
  have h := sum_sdiff (f:=f) (subset hm i)
  rw [holes,sum_pair (a.trans_lt b).ne] at h
  exact h

theorem same_sum {m : ℕ} (hm : 2 ≤ m) (i j : Model) :
    ∑ x ∈ row m i, x = ∑ x ∈ row m j, x := by
  have h := (balance hm i id).trans (balance hm j id).symm
  simp only [id] at h
  have a := bounds hm i
  have b := bounds hm j
  omega
end Seven
