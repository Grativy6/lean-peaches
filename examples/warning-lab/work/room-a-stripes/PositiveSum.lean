import OneAddress

noncomputable section
namespace Stripes.Locator
open Finset

variable {k m p n : ℕ}

/-- The index m is one below the positive distance from the origin. -/
def alternating (m k : ℕ) : ℚ :=
  ∑ i ∈ range (k+1), (w k i:ℚ)/((i:ℚ)+m+1)

def positive (m k : ℕ) : ℚ :=
  ∑ i ∈ range (m+1), if i%2=k%2 then (m.choose i:ℚ)/((k:ℚ)+i+1) else 0

theorem at_offset (k : ℕ) (size : m+3=2^p) :
    value p k= -alternating m k := by
  rw [value,alternating,← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  have cast : (m:ℚ)+3=2^p := by exact_mod_cast size
  rw [offset,← cast,show (2:ℚ)-(m+3)-i = -((i:ℚ)+m+1) by ring,div_neg_eq_neg_div]

theorem alternate_zero (k : ℕ) :
    2*((k:ℚ)+1)*alternating 0 k = 1-(-1:ℚ)^(k+1) := by
  have expansion := add_pow (-2:ℚ) 1 (k+1)
  rw [show (-2:ℚ)+1= -1 by norm_num,sum_range_succ'] at expansion
  simp only [one_pow,mul_one,pow_zero,Nat.choose_zero_right,Nat.cast_one] at expansion
  rw [alternating,mul_sum,expansion,show ∀ x : ℚ, 1-(x+1)= -x from fun x => by ring,
    ← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  have h := congrArg (Nat.cast : ℕ → ℚ) (Nat.add_one_mul_choose_eq k i)
  push_cast at h
  rw [w,← mul_div_assoc,eq_comm]
  push_cast
  symm
  apply (div_eq_iff (by positivity)).mpr
  rw [pow_succ]
  linear_combination 2*(-2:ℚ)^i*h

theorem alternate_next (m k : ℕ) :
    alternating m (k+1)=alternating m k-2*alternating (m+1) k := by
  have pad : alternating m k =
      ∑ i ∈ range (k+1+1), (w k i:ℚ)/((i:ℚ)+m+1) := by
    rw [sum_range_succ]
    simp [alternating,w]
  rw [pad,alternating,sum_range_succ',sum_range_succ' (fun i => (w k i:ℚ)/((i:ℚ)+m+1)),
    alternating,mul_sum,add_sub_right_comm,← sum_sub_distrib]
  congr 1
  · apply sum_congr rfl
    intro i _
    have step : (k+1).choose (i+1)=k.choose i+k.choose (i+1) := Nat.choose_succ_succ k i
    simp only [w,step,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_neg,Int.cast_natCast,
      Nat.cast_add,Int.cast_add,Nat.cast_one,pow_succ]
    rw [show (i:ℚ)+1+m+1=i+(m+1:ℚ)+1 by ring,← mul_div_assoc,← sub_div]
    congr 1;ring
  · simp [w]

theorem positive_next (m k : ℕ) : positive (m+1) k=positive m k+positive m (k+1) := by
  let part := fun (m k i : ℕ) =>
    if i%2=k%2 then (m.choose i:ℚ)/((k:ℚ)+i+1) else 0
  have pad : positive m k=∑ i ∈ range (m+1+1), part m k i := by
    rw [sum_range_succ]
    simp [part,positive]
  rw [pad,sum_range_succ']
  change (∑ i ∈ range (m+1+1), part (m+1) k i) =
    _ + ∑ i ∈ range (m+1), part m (k+1) i
  rw [sum_range_succ',add_right_comm,← sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro i _
    have step : (m+1).choose (i+1)=m.choose i+m.choose (i+1) := Nat.choose_succ_succ m i
    simp only [part,step,show (i+1)%2=k%2 ↔ i%2=(k+1)%2 by omega,Nat.cast_add,Nat.cast_one]
    split
    · rw [show (k:ℚ)+(i+1)+1=(k+1:ℚ)+i+1 by ring,add_div,add_comm]
    · simp
  · simp [part]

theorem interchange (m k : ℕ) : (2:ℚ)^m*alternating m k=(-1:ℚ)^k*positive m k := by
  induction m generalizing k with
  | zero =>
    have base := alternate_zero k
    rw [pow_succ] at base
    rcases (show k%2=0 ∨ k%2=1 by omega) with even|odd
    · have sign := (Nat.even_iff.mpr even).neg_one_pow (α:=ℚ)
      rw [sign] at base
      simp [positive,even,sign]
      rw [← one_div]
      apply (eq_div_iff (by positivity)).mpr
      linarith
    · have sign := (Nat.odd_iff.mpr odd).neg_one_pow (α:=ℚ)
      rw [sign] at base
      simp [positive,odd,sign]
      exact (mul_eq_zero.mp (by linarith : 2*((k:ℚ)+1)*alternating 0 k=0)).resolve_left (by positivity)
  | succ m ih =>
    have second := ih (k+1)
    rw [alternate_next,pow_succ] at second
    rw [pow_succ,positive_next]
    linear_combination (ih k)-second

theorem sum_pos (size : 1 ≤ m) (k : ℕ) : 0 < positive m k := by
  apply Finset.sum_pos'
  · intro i _
    split <;> positivity
  · refine ⟨k%2,mem_range_succ_iff.mpr (by omega),?_⟩
    rw [ite_eq_left (Nat.mod_mod _ _)]
    have := Nat.choose_pos (by omega : k%2 ≤ m)
    positivity

theorem nonzero (gap : 3 ≤ p) (k : ℕ) : value p k≠0 := by
  let m := 2^p-3
  have low := Nat.pow_le_pow_right (by decide : 0<2) gap
  rw [at_offset k (by unfold m;omega : m+3=2^p),neg_ne_zero]
  intro z
  have eq := interchange m k
  rw [z,mul_zero] at eq
  exact mul_ne_zero (by simp : (-1:ℚ)^k≠0) (sum_pos (by unfold m;omega : 1 ≤ m) k).ne' eq.symm

end Stripes.Locator
