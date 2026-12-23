import LowAddresses
import EvenConditional

noncomputable section
namespace Stripes.Density
open Polynomial Finset Window.Settling Window.Roots
open scoped Classical

def samples (k a d : ℕ) := if a ≤ k then rank k a d + 1 else 0
def roots (k a d : ℕ) := (points (disk k a d)).card

theorem split_samples (k a d : ℕ) :
    samples k a d = samples k a (d+1)+samples k (a+2^d) (d+1) := by
  obtain ⟨l,r⟩ := child_ranks k a d
  have pos := Nat.two_pow_pos d
  unfold samples
  by_cases h : a+2^d ≤ k
  · have p : 0 < rank k a d := Nat.div_pos (by omega) (Nat.two_pow_pos _)
    split_ifs <;> omega
  · have s : rank k a d=0 :=
      Nat.div_eq_of_lt (by omega : k-a < 2^d)
    split_ifs <;> omega

theorem sample_total (k d : ℕ) :
    (∑ a ∈ range (2^d), samples k a d) = k+1 := by
  induction d with
  | zero => simp [samples,rank]
  | succ d ih =>
    rw [pow_succ, mul_two,sum_range_add,← sum_add_distrib,← ih]
    apply sum_congr rfl
    intro a _
    rw [split_samples k a d,add_comm (2^d) a]

theorem degree_total (k d : ℕ) : (∑ a ∈ range (2^d), size k a d) ≤ k := by
  induction d with
  | zero =>
    simpa [size,disk,onDisk] using
      (le_of_eq ((Parity.monic_degree (cleared_degree k).1).trans (cleared_degree k).2))
  | succ d ih =>
    rw [pow_succ,mul_two,sum_range_add,← sum_add_distrib]
    apply le_trans _ ih
    apply sum_le_sum
    intro a _
    rw [add_comm (2^d) a]
    exact Stripes.split (cleared k) a d

theorem root_total (k d : ℕ) : (∑ a ∈ range (2^d), roots k a d) = (places k).card := by
  induction d with
  | zero => simp [roots,disk,onDisk];rfl
  | succ d ih =>
    rw [pow_succ,mul_two,sum_range_add,← sum_add_distrib,← ih]
    apply sum_congr rfl
    intro a _
    rw [add_comm (2^d) a]
    simpa only [roots,disk,nesting,mul_zero,mul_one,add_zero] using
      (Parity.exact_step (onDisk a d (cleared k))).symm

def rich (k a d : ℕ) := a ≤ k ∧ 2 ≤ surplus k a d
def weakSet (k d : ℕ) := (range (2^d)).filter (fun a => weak k a d)
def richSet (k d : ℕ) := (range (2^d)).filter (fun a => rich k a d)

/-- Every disk with two units of surplus is paid for by a weak disk.
    The extra one comes from starting with k+1 samples and degree k. -/
theorem budget_total (k d : ℕ) : (richSet k d).card+1 ≤ (weakSet k d).card := by
  have step (a : ℕ) (lo : a < 2^d) :
      samples k a d + (if rich k a d then 1 else 0) ≤
      size k a d + (if weak k a d then 1 else 0) := by
    have le := expanded (k:=k) lo
    unfold samples rich weak
    split_ifs <;> omega
  have total := Finset.sum_le_sum (s:=range (2^d)) (fun i h => step i (mem_range.mp h))
  rw [sum_add_distrib,sum_add_distrib,sample_total] at total
  rw [richSet,weakSet,card_filter,card_filter]
  have h := degree_total k d
  omega

theorem weak_bound (k d : ℕ) : (weakSet k d).card ≤ tri d+1 := by
  have h : weakSet k d ⊆ range (tri d+1) := by
    intro a ha
    obtain ⟨mem,empty⟩ := mem_filter.mp ha
    exact mem_range_succ_iff.mpr (weak_low (mem_range.mp mem) empty)
  exact (card_le_card h).trans (card_range _).le

theorem rich_bound (k d : ℕ) : (richSet k d).card ≤ tri d :=
  Nat.le_of_succ_le_succ ((budget_total k d).trans (weak_bound k d))

theorem weak_refined (k d h : ℕ) (large : 4 ≤ h) (early : tri d < 2^h) :
    (weakSet k d).card ≤ tri h+(d-h)+1+(richSet k h).card := by
  have cover : weakSet k d ⊆ range (tri h+(d-h)+1) ∪ richSet k h := by
    intro a mem
    obtain ⟨lt,bad⟩ := mem_filter.mp mem
    rcases confined (mem_range.mp lt) early large bad with low|⟨low,sur⟩
    · exact mem_union_left _ (mem_range_succ_iff.mpr low)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr low,bad.1,sur⟩)
  have le := (card_le_card cover).trans (card_union_le _ _)
  rwa [card_range] at le

theorem missing_bound {k d : ℕ} (depth : k < 2^d) :
    k+1 ≤ (places k).card + (weakSet k d).card + (richSet k d).card := by
  have step (a : ℕ) :
      samples k a d ≤ roots k a d + (if weak k a d then 1 else 0) +
        (if rich k a d then 1 else 0) := by
    have low : rank k a d=0 :=
      Nat.div_eq_of_lt ((Nat.sub_le k a).trans_lt depth)
    have one : size k a d=1 → roots k a d=1 := by
      intro eq
      exact (Parity.exact_at_one eq.le).trans eq
    have s : surplus k a d=size k a d := by rw [surplus,low,Nat.sub_zero]
    unfold samples weak rich
    split_ifs <;> omega
  have total := Finset.sum_le_sum (s:=range (2^d)) (fun a _ => step a)
  rw [sum_add_distrib,sum_add_distrib,sample_total,root_total] at total
  rwa [weakSet,richSet,card_filter,card_filter]

/-- A tunable degree deficit bound in terms of the binary length d
    and a second, much smaller depth h. -/
theorem two_level_bound {k d h : ℕ} (depth : k < 2^d) (large : 4 ≤ h)
    (early : tri d < 2^h) :
    k - (places k).card ≤ 2*(d-h)+4*tri h := by
  have m := missing_bound depth
  have r := budget_total k d
  have w := weak_refined k d h large early
  have c := rich_bound k h
  omega

theorem quadratic_bound {k d : ℕ} (depth : k < 2^d) :
    k - (places k).card ≤ 2*tri d := by
  have m := missing_bound depth
  have w := weak_bound k d
  have h := budget_total k d
  omega

end Stripes.Density
