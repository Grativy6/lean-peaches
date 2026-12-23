import RightInterval

/- Compare a candidate with the sample at sixteen. Their two square
   tests read the same low bits, even if the block sizes differ. -/
noncomputable section
namespace Stripes.Binary
open Center Slide SquareTest Seven

variable {m i s b w t u y : ℕ}

def C (b i : ℕ) := (2:ℚ)^i.log2*shortPrice b i

def first := C 0 16

def Reads (m y : ℕ) := High (first*(y:ℚ)^2-2) (↑(m-4:ℕ))

theorem unit_cost (side : b ≤ 1) (wide : 4 ≤ i.log2) : High (C b i) 0 := by
  have big : i ≠ 0 := by intro z;rw [z] at wide;exact absurd wide (by decide)
  exact (exact_short wide (Nat.log2_self_le big) Nat.lt_log2_self side).high.of_le (by omega)

theorem first_cost : Exact first 1 := by
  change Exact (2^4*shortPrice 0 16) 1
  exact exact_short (by decide) (by decide) (by decide) (by decide)

theorem first_size : -(2:ℚ)^20 ≤ first ∧ first < 0 := by
  obtain ⟨low,neg⟩ := price_size (by decide : 16 ≤ 16) 0
  change -(2:ℚ)^20 ≤ 2^4*shortPrice 0 16 ∧ 2^4*shortPrice 0 16 < 0
  constructor <;> linarith

theorem compare_square (ok : Witness b m (right 1 3 m y) i w u) (side : b ≤ 1)
    (test : Reads m y) :
    High (first*w-2*C b i) (↑(m-i.log2:ℕ)) := by
  have low := ok.large
  have now := offset_square ok side
  rw [max_eq_right (by omega : 3 ≤ i.log2)] at now
  have left := (first_cost.high.mul now).of_le (by omega : (↑(m-i.log2:ℕ):ℤ) ≤ _)
  have right := ((unit_cost side low).mul test).of_le (by omega : (↑(m-i.log2:ℕ):ℤ) ≤ _)
  convert left.add right using 1
  unfold C
  ring

theorem far_exponential (big : 64 ≤ i) : 2^24*(i+1)^2 ≤ 2^(i-1) := by
  induction i,big using Nat.le_induction with
  | base => decide
  | succ n low ih =>
    rw [show n+1-1=n-1+1 by omega,pow_succ 2 (n-1)]
    nlinarith

theorem far_price (big : 64 ≤ i) (b : ℕ) : shortPrice b i < -(2:ℚ)^20 := by
  have large : (64:ℚ) ≤ i := by exact_mod_cast big
  have hi : harmonic (i-1) ≤ i := (harmonic_size (i-1)).2.trans
    (by exact_mod_cast Nat.sub_le i 1)
  have pay := (part_size (show 2 ≤ i by omega)).1
  have force : (2:ℚ)^24*(i+1)^2 ≤ 2^(i-1) := by exact_mod_cast far_exponential big
  rw [shortPrice]
  split
  · unfold evenPart
    nlinarith
  have eq : (2:ℚ)^i=2^(i-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  have enough : (harmonic (i-1)-1+2^20)*(i+1:ℚ)^2+2^(i-1)*2 < (part i-1)*(i+1:ℚ) := by
    have one := mul_le_mul_of_nonneg_right hi (sq_nonneg (i+1:ℚ))
    have two := mul_le_mul_of_nonneg_left force (by linarith : 0 ≤ (i:ℚ)-1)
    have three := mul_le_mul_of_nonneg_right pay (by positivity : 0 ≤ (i:ℚ)+1)
    linarith [sq_nonneg (i:ℚ),mul_le_mul_of_nonneg_right large (sq_nonneg (i+1:ℚ))]
  rw [oddPart,eq]
  field_simp
  linarith

theorem comparison_size (ok : Witness b m t i w u) (big : 64 ≤ i) :
    0 < first*w-2*C b i ∧ first*w-2*C b i ≤ (2:ℚ)^(i.log2+i+1) := by
  have low := ok.large
  have bound : (w:ℚ) ≤ 2^i.log2 := by
    exact_mod_cast (ok.cap.le.trans (Nat.pow_le_pow_right (by decide)
      (by omega : i.log2-2+1 ≤ i.log2)))
  obtain ⟨cheap,negative⟩ := first_size
  have price := (price_size (by omega : 16 ≤ i) b).1
  have force := mul_lt_mul_of_pos_left (far_price big b) (by positivity : (0:ℚ) < 2^i.log2)
  have left := mul_le_mul_of_nonneg_right cheap (by positivity : 0 ≤ (w:ℚ))
  have right := mul_nonpos_of_nonpos_of_nonneg negative.le (by positivity : 0 ≤ (w:ℚ))
  rw [C,pow_succ 2 (i.log2+i),pow_add]
  constructor
  · linarith
  linarith [mul_le_mul_of_nonneg_left price (by positivity : (0:ℚ) ≤ 2^i.log2)]

end Stripes.Binary
