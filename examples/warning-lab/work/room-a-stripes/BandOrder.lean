import BandLoss

namespace Stripes.Binary
open SquareTest Expansion

variable {m n b i w u y q j : ℕ}

/-- The logarithm of the harmonic index. The leading samples pay one
    extra zero, putting them with the preceding group. -/
def groupIndex (i b : ℕ) := i.log2-debit i b i.log2

theorem group_bounds (ok : Witness b m (right 1 3 m y) i w u) (side : b ≤ 1) :
    2^(groupIndex i b) ≤ i ∧ i ≤ 2^(groupIndex i b+1)+1 := by
  obtain ⟨lo,hi⟩ := harmonic_level ok.large ok.low ok.hi side
  unfold groupIndex
  omega

theorem block_order (ok : Witness b m (right 1 3 m y) i w u)
    (odd : ¬(2:ℤ) ∣ (u:ℤ)) : OrderTwo (debit i b i.log2) (w:ℤ) := by
  obtain ⟨r,_,off,blk,_⟩ := ok.read
  simpa [off.unique (OrderTwo.unit odd)] using blk

theorem exact_shift (late : 28 ≤ m) (ok : Witness b m (right 1 3 m y) i w u)
    (odd : ¬(2:ℤ) ∣ (u:ℤ)) (tall : 8 ≤ i.log2) :
    OrderTwo (m-groupIndex i b) ((y:ℤ)-u) := by
  have cost := (OrderTwo.pow (m-i.log2)).mul (block_order ok odd)
  have le := ok.limit
  have room := (covers late).2
  have one : debit i b i.log2 ≤ 1 := by unfold debit;split <;> omega
  have group : m-i.log2+debit i b i.log2=m-groupIndex i b := by
    unfold groupIndex;omega
  rw [group] at cost
  have diff := cost.add (dvd_neg.mpr (pow_dvd_pow (2:ℤ)
    (by omega : m-groupIndex i b+1 ≤ m-3)))
  have form : (2:ℤ)^(m-3)+y=2^(m-i.log2)*w+u := by
    have raw := ok.form
    rw [right,mul_one] at raw
    exact_mod_cast raw
  convert diff using 1
  linarith

theorem exact_offset (late : 28 ≤ m) (mir : Mirror m y)
    (ok : Witness b m (right 1 3 m y) i w u)
    (tall : 8 ≤ i.log2) :
    OrderTwo (m-groupIndex i b+1) (squareForm u:ℤ) := by
  have odd := square_odd (by omega) (root_offset late mir ok (by omega))
  have shift := exact_shift late ok odd tall
  have le := ok.limit
  have room := (covers late).2
  have span : 7 ≤ groupIndex i b ∧ groupIndex i b ≤ i.log2 := by
    unfold groupIndex debit;split <;> omega
  have twice : OrderTwo 1 ((2:ℤ)*u) := by
    simpa using (OrderTwo.pow 1).mul (OrderTwo.unit odd)
  have pair : OrderTwo 1 ((u:ℤ)+y) := by
    convert twice.add (dvd_trans (pow_dvd_pow (2:ℤ)
      (by omega : 1+1 ≤ m-groupIndex i b)) shift.lower) using 1
    ring
  have main := (shift.neg.mul pair).mul
    (OrderTwo.unit (by decide : ¬(2:ℤ) ∣ 16368508691))
  have cost : (2:ℤ)^(m-5) ∣ (squareForm y:ℤ) := by exact_mod_cast original_square mir.test
  have pay := main.add (dvd_trans (pow_dvd_pow (2:ℤ) (by omega)) cost)
  convert pay using 1
  unfold squareForm
  push_cast
  ring

theorem sample_upper (live : 0 < u) (paid : 2^(m-i.log2+1) ∣ squareForm u)
    (size : 2^i*u < 2^(m+i.log2)) : 2*i < m+3*i.log2+33 := by
  have small := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    ((Nat.le_mul_of_pos_right _ live).trans_lt size)
  have offset : u < 2^(m+i.log2-i) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^i)
    rwa [← pow_add,Nat.add_sub_of_le small.le]
  have bound : squareForm u < 2^34*u^2 := by
    unfold squareForm
    nlinarith [show 0 < u^2 by positivity]
  have next : squareForm u < 2^(34+2*(m+i.log2-i)) := by
    rw [pow_add,mul_comm 2 (m+i.log2-i),pow_mul]
    exact bound.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left offset.le 2))
  have pos : 0 < squareForm u := by unfold squareForm;omega
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    ((Nat.le_of_dvd pos paid).trans_lt next)
  omega

end Stripes.Binary
