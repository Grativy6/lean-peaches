import PositiveSum

noncomputable section
namespace Stripes.Locator
open Center Run Finset

variable {k p i : ℕ}

theorem gap_price (big : 2 ≤ k) :
    3 ≤ gap k ∧ Exact (w k 2:ℚ) ((gap k:ℤ)-1) := by
  let b := k%2
  let N := k-b
  have fit : b < 2 := Nat.mod_lt _ (by decide)
  have order := Address.nat_price (by unfold N;omega : 0<N)
  have even : 2 ∣ N := Nat.dvd_sub_mod _
  have high : 1 ≤ N.factorization 2 := Nat.prime_two.factorization_pos_of_dvd (by unfold N;omega) even
  have step := second_change b high order
  have sum : N+b=k := Nat.sub_add_cancel (Nat.mod_le k _)
  rw [sum,show w b 2=0 by simp [w,Nat.choose_eq_zero_of_lt fit],
    Int.cast_zero,sub_zero] at step
  change 3 ≤ N.factorization 2+2 ∧ _
  refine ⟨by omega,?_⟩
  convert step using 1
  unfold gap N b
  omega

theorem offset_price (large : 3 ≤ p) :
    Exact (offset p) 1 ∧ Exact (offset p-(2:ℕ)) p := by
  have shift : Exact ((2:ℚ)^p) p := by simpa using Moments.pow_cost p 1
  have first : Exact (2:ℚ) 1 := by simpa using of_order (OrderTwo.pow 1)
  constructor
  · rw [offset,sub_eq_add_neg]
    exact first.add (shift.high.neg.of_le (by omega))
  · rw [offset,Nat.cast_ofNat,sub_right_comm,sub_self,zero_sub]
    exact ⟨neg_ne_zero.mpr shift.ne,by rw [padicValRat.neg,shift.eq]⟩

theorem integral (big : 2 ≤ k) : High (value (gap k) k) 0 := by
  obtain ⟨large,fee⟩ := gap_price big
  obtain ⟨zero,two⟩ := offset_price large
  let s := range (k+1)
  have z : 0 ∈ s := mem_range.mpr (Nat.succ_pos _)
  have t : 2 ∈ s.erase 0 := mem_erase.mpr ⟨by decide,mem_range_succ_iff.mpr big⟩
  have zC : Exact ((w k 0:ℚ)/(offset (gap k)-(0:ℕ))) (-1) := by
    have one : Exact (1:ℚ) 0 := by simpa using of_order (OrderTwo.pow 0)
    simpa [w] using one.div zero
  have tC : Exact ((w k 2:ℚ)/(offset (gap k)-(2:ℕ))) (-1) := by
    convert fee.div two using 1
    omega
  rw [value,← add_sum_erase _ _ z,← add_sum_erase _ _ t,← add_assoc]
  refine High.add (cancel_equal zC tC) ?_
  apply High.sum
  intro j mem
  obtain ⟨diff,left⟩ := mem_erase.mp mem
  obtain ⟨ne,lt⟩ := mem_erase.mp left
  obtain ⟨u,cap,price⟩ := negative_price large (by omega) diff
  have := Nat.log_lt_self 2 ne
  exact ((weight (mem_range_succ_iff.mp lt)).div price).high.of_le (by omega)

theorem shape (big : 2 ≤ k) : Shape (place k) (length k) (gap k) := by
  have large := (gap_price big).1
  have pos := (integral big).resolve_left (nonzero large k)
  have high : gap k < length k := by unfold length;omega
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) high.le
  exact ⟨large,high,by unfold place Run.address;omega⟩

/-- Either formula can be used. The second uses only the summands
    i congruent to k modulo 2, with i ≤ 2^p - 3. -/
theorem positive_order (k : ℕ) (large : 3 ≤ p) :
    padicValRat 2 (value p k)=padicValRat 2 (positive (2^p-3) k)-((2^p-3:ℕ):ℤ) := by
  let m := 2^p-3
  have low := Nat.pow_le_pow_right (by decide : 0<2) large
  have eq := at_offset k (by unfold m;omega : m+3=2^p)
  have nz : alternating m k ≠ 0 := by
    intro z
    apply nonzero large k
    rw [eq,z,neg_zero]
  have pos := (sum_pos (by unfold m;omega : 1 ≤ m) k).ne'
  have orders := congrArg (padicValRat 2) (interchange m k)
  have price : Exact ((2:ℚ)^m) m := by simpa using Moments.pow_cost m 1
  rw [padicValRat.mul price.ne nz,price.eq,
    padicValRat.mul (by simp : (-1:ℚ)^k≠0) pos,padicValRat.pow,
    padicValRat.neg,padicValRat.one,mul_zero,zero_add] at orders
  rw [eq,padicValRat.neg]
  change _ = padicValRat 2 (positive m k)-(m:ℤ)
  omega

end Stripes.Locator
