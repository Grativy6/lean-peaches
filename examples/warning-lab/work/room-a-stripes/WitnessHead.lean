import WitnessWindow

namespace Stripes.Left
open Expansion

variable {m h a t j : ℕ}

/-- Set the first ten bits to h, fill the rest with ones. The low bit
    may be toggled without affecting any of the blank-window tests. -/
def filled (m h : ℕ) := h*2^(m-10) ||| (2^(m-10)-1)

def fitsHead (h : ℕ) :=
  (128 ≤ h ∧ h<133) ∨ (256 ≤ h ∧ h<266) ∨ (384 ≤ h ∧ h<398)

theorem filled_digit (m h j : ℕ) : (filled m h).testBit j =
    if j < m-10 then true else h.testBit (j-(m-10)) := by
  rw [filled,Nat.testBit_or,Nat.testBit_mul_two_pow,Nat.testBit_two_pow_sub_one]
  by_cases lt : j < m-10
  · simp [lt]
  simp [lt,le_of_not_gt lt]

theorem filled_high (m h : ℕ) (k : ℕ) :
    (filled m h).testBit (k+(m-10)) = h.testBit k := by
  rw [filled_digit,ite_eq_right (by omega),Nat.add_sub_cancel]

theorem filled_size (late : 28 ≤ m) (cap : h < 512) : filled m h < 2^(m-1) := by
  apply Nat.or_lt_two_pow
  · have := Nat.mul_lt_mul_of_pos_right cap (Nat.two_pow_pos (m-10))
    rwa [show (512:ℕ)=2^9 by decide,← pow_add,show 9+(m-10)=m-1 by omega] at this
  have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : m-10 ≤ m-1)
  have := Nat.two_pow_pos (m-1)
  omega

theorem filled_test (late : 28 ≤ m) (same : ∀ i, i ≠ 0 → t.testBit i=(filled m h).testBit i) :
    openCase m t ↔ t.testBit 0=true ∧ fitsHead h := by
  have eq : prefixValue m 10 t = h := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [prefixValue,Nat.testBit_div_two_pow,same _ (by omega),filled_high]
  have stop (s : ℕ) (lo : 4 ≤ s) (hi : s ≤ m.log2) : ¬blank m t s := by
    obtain ⟨a,b,c⟩ := last_range late lo hi
    have long : 10 < lastPos s := by unfold lastPos;split <;> omega
    intro test
    have atEnd := test _ a le_rfl
    rw [atDigit,same _ (by omega),filled_digit,ite_eq_left (by omega)] at atEnd
    contradiction
  rw [read_blank late]
  have none : ¬∃ s, 4 ≤ s ∧ s ≤ m.log2 ∧ blank m t s := by
    rintro ⟨s,a,b,c⟩
    exact stop s a b c
  rw [or_iff_left none]
  simp only [front,strip,eq,Nat.odd_iff,Nat.testBit_zero,decide_eq_true_eq,fitsHead]

theorem pair_head (late : 28 ≤ m) (low : 2 ≤ j) (hi : j ≤ 4) (cap : h < 512)
    (pass : fitsHead h) (change : ¬ fitsHead (h ^^^ 2^(10-j))) : needed m j := by
  let x := filled m h
  let y := x ^^^ 2^(m-j)
  have same (i : ℕ) (ne : i ≠ m-j) : x.testBit i=y.testBit i := (untouched _ ne).symm
  have odd : x.testBit 0=true := by rw [show x=filled m h from rfl,filled_digit,ite_eq_left (by omega)]
  have other : y.testBit 0=true := (same _ (by omega)).symm.trans odd
  have small := filled_size late cap
  have tiny : y < 2^(m-1) := Nat.xor_lt_two_pow small
    (Nat.pow_lt_pow_right (by decide) (by omega : m-j < m-1))
  refine ⟨x,y,mark_low odd,small.le,mark_low other,tiny.le,
    (filled_test (h:=h) late (fun _ _ => rfl)).mpr ⟨odd,pass⟩,?_,same⟩
  have digits (i : ℕ) (_ : i≠0) :
      y.testBit i=(filled m (h ^^^ 2^(10-j))).testBit i := by
    unfold y x
    rw [Nat.testBit_xor,filled_digit,filled_digit,Nat.testBit_two_pow]
    by_cases lo : i < m-10
    · rw [ite_eq_left lo,ite_eq_left lo,decide_eq_false (by omega : ¬m-j=i)]
      simp
    rw [ite_eq_right lo,ite_eq_right lo,Nat.testBit_xor,Nat.testBit_two_pow]
    simp only [show (10-j=i-(m-10)) = (m-j=i) by apply propext;omega]
  exact fun hit => change ((filled_test late digits).mp hit).2

theorem parity_needed (late : 28 ≤ m) : needed m m := by
  let x := filled m 128
  let y := x ^^^ 2^0
  have same (i : ℕ) (ne : i≠0) : x.testBit i=y.testBit i := (untouched _ ne).symm
  have odd : x.testBit 0=true := by unfold x;rw [filled_digit,ite_eq_left (by omega)]
  have even : y.testBit 0=false := by unfold y;rw [Nat.testBit_xor,Nat.testBit_two_pow,odd];rfl
  have live : y.testBit 1=true := by
    rw [← same _ (by decide)]
    unfold x
    rw [filled_digit,ite_eq_left (by omega)]
  have small := filled_size late (by decide : 128 < 512)
  have tiny : y < 2^(m-1) := Nat.xor_lt_two_pow small
    (Nat.pow_lt_pow_right (by decide) (by omega : 0 < m-1))
  refine ⟨x,y,mark_low odd,small.le,mark_low live,tiny.le,?_,?_,by simpa using same⟩
  · exact (filled_test (h:=128) late (fun _ _ => rfl)).mpr ⟨odd,by unfold fitsHead;decide⟩
  intro ok
  have := ((filled_test (h:=128) late (fun i h => (same i h).symm)).mp ok).1
  rw [even] at this
  contradiction

/-- Sharp for this exact screen. A different screen could have a different cost. -/
theorem every_position (late : 28 ≤ m) (whereAt : j=m ∨ 2 ≤ j ∧ j ≤ headLength m) :
    needed m j := by
  rcases whereAt with rfl|⟨low,hi⟩
  · exact parity_needed late
  by_cases tail : 5 ≤ j
  · exact covers_digit late tail hi
  rcases (show j=2 ∨ j=3 ∨ j=4 by omega) with rfl|rfl|rfl
  · apply pair_head late (by decide) (by decide) (by decide : 256 < 512) <;>
      unfold fitsHead <;> decide
  · apply pair_head late (by decide) (by decide) (by decide : 128 < 512) <;>
      unfold fitsHead <;> decide
  · apply pair_head late (by decide) (by decide) (by decide : 128 < 512) <;>
      unfold fitsHead <;> decide

end Stripes.Left
