import CenterTurn

noncomputable section
namespace Stripes.Moments
open Polynomial Finset

variable {k a d n i : ℕ}

def outside (a n : ℕ) := (range (n+1)).erase a
def poles (a d : ℕ) (s : Finset ℕ) := ∏ i ∈ s, onDisk a d (pole i)
def rest (a d n : ℕ) := poles a d (outside a n)
def term (k a d n i : ℕ) :=
  C (w k i)*poles a d ((range (n+1)).erase i)

theorem all_poles (a d n : ℕ) :
    onDisk a d (base n)=poles a d (range (n+1)) := by
  induction n with
  | zero => simp [poles,base,pole]
  | succ i ih =>
    rw [base_next,disk_mul,ih,poles,poles,prod_range_succ _ (i+1),mul_comm]

theorem disk_sum (k a d n : ℕ) :
    onDisk a d (segment k n) = ∑ i ∈ range (n+1), term k a d n i := by
  induction n with
  | zero => simp [poles,segment,term,w,onDisk]
  | succ j ih =>
    rw [segment_next,disk_add,disk_mul,disk_mul,ih,all_poles,mul_sum,
      sum_range_succ _ (j+1)]
    congr 1
    · apply sum_congr rfl
      intro i hi
      have ne : j+1 ≠ i := (mem_range.mp hi).ne'
      have no : j+1 ∉ (range (j+1)).erase i := by simp
      rw [term,term,poles,poles,range_add_one (n:=j+1),erase_insert_of_ne ne,prod_insert no]
      ring
    · rw [term,range_add_one (n:=j+1),erase_insert notMem_range_self]
      simp [onDisk]

theorem remove_self (a d : ℕ) :
    onDisk a d (pole a) = C ((2:ℤ)^d)*X := by
  simp [pole_term]

theorem rest_eq (old : a ≤ n) (d : ℕ) :
    onDisk a d (base n) = C ((2:ℤ)^d)*X*rest a d n := by
  rw [all_poles,rest,outside,← remove_self]
  exact (mul_prod_erase _ _ (mem_range_succ_iff.mpr old)).symm

theorem split_sum (old : a ≤ n) (k d : ℕ) :
    onDisk a d (segment k n)=C (w k a)*rest a d n+
      ∑ i ∈ outside a n, term k a d n i := by
  rw [disk_sum,← add_sum_erase _ _ (mem_range_succ_iff.mpr old)]
  rfl

theorem term_eq (old : a ≤ n) (mem : i ∈ outside a n) (k d : ℕ) :
    term k a d n i =
    C ((2:ℤ)^d*w k i)*X*poles a d ((outside a n).erase i) := by
  have diff := (mem_erase.mp mem).1
  have present : a ∈ (range (n+1)).erase i :=
    mem_erase.mpr ⟨diff.symm,mem_range_succ_iff.mpr old⟩
  rw [term,poles,← mul_prod_erase _ _ present,remove_self,erase_right_comm,C_mul]
  unfold outside poles
  ring

/-- Rational coefficients of the local integer polynomial. -/
def atQ (P : ℤ[X]) (j : ℕ) : ℚ := ((P.coeff j:ℤ):ℚ)

def atom (a d k i : ℕ) (j : ℕ) : ℚ :=
  (w k i:ℚ)*(2:ℚ)^(d*j) / ((a:ℚ)-i)^j

def part (k a d n j : ℕ) := ∑ i ∈ outside a n, atom a d k i j

theorem coefficients (old : a ≤ n) (k d j : ℕ) :
    atQ (onDisk a d (segment k n)) j =
      atQ (rest a d n) j*(w k a:ℚ)+∑ i ∈ outside a n, atQ (term k a d n i) j := by
  rw [split_sum old]
  simp only [atQ,coeff_add,coeff_C_mul,finsetSum_coeff,Int.cast_add,Int.cast_mul,Int.cast_sum]
  rw [mul_comm]

theorem at_zero (old : a ≤ n) (k d : ℕ) :
    atQ (onDisk a d (segment k n)) 0 = atQ (rest a d n) 0*(w k a:ℚ) := by
  rw [coefficients old,add_eq_left]
  apply sum_eq_zero
  intro j mem
  rw [term_eq old mem]
  rw [mul_assoc,atQ,coeff_C_mul,coeff_X_mul_zero,mul_zero,Int.cast_zero]

theorem term_first (old : a ≤ n) (mem : i ∈ outside a n) (k d j : ℕ) :
    atQ (term k a d n i) (j+1) =
      (2:ℚ)^d*(w k i:ℚ)*atQ (poles a d ((outside a n).erase i)) j := by
  rw [term_eq old mem,mul_assoc,atQ,coeff_C_mul,coeff_X_mul]
  simp [atQ]

theorem rest_zero (mem : i ∈ outside a n) (d : ℕ) :
    atQ (rest a d n) 0 =
      ((a:ℚ)-i)*atQ (poles a d ((outside a n).erase i)) 0 := by
  rw [rest,poles,← mul_prod_erase _ _ mem,pole_term,add_mul,
      mul_assoc (C ((2:ℤ)^d)) X]
  rw [atQ,coeff_add,coeff_C_mul,coeff_C_mul,coeff_X_mul_zero,mul_zero,add_zero]
  simp [atQ,poles]

theorem rest_next (mem : i ∈ outside a n) (d j : ℕ) :
    atQ (rest a d n) (j+1) =
      ((a:ℚ)-i)*atQ (poles a d ((outside a n).erase i)) (j+1)+
        2^d*atQ (poles a d ((outside a n).erase i)) j := by
  rw [rest,poles,← mul_prod_erase _ _ mem,pole_term,add_mul,
      mul_assoc (C ((2:ℤ)^d)) X]
  rw [atQ,coeff_add,coeff_C_mul,coeff_C_mul,coeff_X_mul]
  simp [atQ,poles]

end Stripes.Moments
