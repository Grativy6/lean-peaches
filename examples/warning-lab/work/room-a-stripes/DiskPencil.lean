import QuadraticOrder
import ExactSplit

noncomputable section
namespace Stripes.Lift
open Finset Polynomial

def stepX (d : ℕ) : ℤ[X] := C ((2:ℤ)^d) * X
def factorAt (r d i : ℕ) : ℤ[X] := C ((A r:ℤ)-i) + stepX d
def productAt (r d : ℕ) (s : Finset ℕ) := ∏ i ∈ s, factorAt r d i
def Q (r : ℕ) (s : Finset ℕ) := ∏ i ∈ s, ((A r:ℤ)-i)

theorem base_expansion (r d n : ℕ) :
    onDisk (A r) d (base n) = productAt r d (range (n+1)) := by
  induction n with
  | zero => simp [base,onDisk,productAt,factorAt,stepX]
  | succ n ih =>
    rw [base_next,disk_mul,pole_term,ih,productAt,productAt,prod_range_succ _ (n+1),mul_comm]
    rfl

theorem full_expansion (r d k n : ℕ) :
    onDisk (A r) d (segment k n) =
      ∑ i ∈ range (n+1), C (w k i) * productAt r d ((range (n+1)).erase i) := by
  induction n with
  | zero => simp [segment,onDisk,productAt,w]
  | succ n ih =>
    rw [range_add_one,sum_insert notMem_range_self,erase_insert notMem_range_self,
      segment_next,disk_add,disk_mul,disk_mul,base_expansion,
      show onDisk (A r) d (C (w k (n+1))) = C (w k (n+1)) by simp [onDisk],
      add_comm,ih,Finset.mul_sum]
    congr 1
    apply sum_congr rfl
    intro i hi
    have lt := mem_range.mp hi
    have outside : n+1 ∉ (range (n+1)).erase i := by simp
    rw [productAt,productAt,erase_insert_of_ne (by omega : n+1 ≠ i),
      prod_insert outside,pole_term,mul_left_comm]
    rfl

theorem center_mem (r : ℕ) : A r ∈ range (2*A r+1) := mem_range.mpr (by omega)

theorem pull_center (r d : ℕ) {s : Finset ℕ} (mem : A r ∈ s) :
    productAt r d s = stepX d * productAt r d (s.erase (A r)) := by
  unfold productAt
  rw [← mul_prod_erase s (factorAt r d) mem]
  simp [factorAt]

theorem center_base (r d : ℕ) :
    onDisk (A r) d (base (2*A r)) = stepX d * productAt r d (indices r) := by
  rw [base_expansion,pull_center r d (center_mem r)]
  rfl

theorem center_expansion (r d k : ℕ) :
    onDisk (A r) d (segment k (2*A r)) =
      C (w k (A r)) * productAt r d (indices r) +
      ∑ i ∈ indices r, C (w k i) * (stepX d * productAt r d ((indices r).erase i)) := by
  rw [full_expansion,← add_sum_erase _ _ (center_mem r)]
  congr 1
  refine sum_congr rfl ?_
  intro i hi
  have ne := (mem_erase.mp hi).1
  have mem := mem_erase.mpr ⟨Ne.symm ne,center_mem r⟩
  rw [pull_center r d mem,Finset.erase_right_comm]
  rfl

end Stripes.Lift
