import BinaryPrice

/- The order calculation uses the 2-adic size. Here the same finite price
   is strictly negative in the ordinary ordering of the rationals. -/
noncomputable section
namespace Stripes.Binary
open SquareTest Finset

variable {i : ℕ}

theorem harmonic_size (n : ℕ) : 0 ≤ harmonic n ∧ harmonic n ≤ n := by
  unfold harmonic
  refine ⟨sum_nonneg (fun j _ => by positivity),?_⟩
  simpa using sum_le_card_nsmul (range n) (fun j => (1:ℚ)/(j+1)) 1
    (fun j _ => div_le_self (by decide) (by simp))

theorem part_size (low : 2 ≤ i) : (2:ℚ)^(i-1) ≤ part i ∧ part i ≤ 2^i := by
  have span (j : ℕ) (mem : j ∈ range (i-1)) : 1 ≤ (i:ℚ)-(j+1:ℕ) := by
    have := mem_range.mp mem
    rw [le_sub_iff_add_le]
    exact_mod_cast (by omega : 1+(j+1) ≤ i)
  unfold part V
  constructor
  · have top : i-2 ∈ range (i-1) := mem_range.mpr (by omega)
    apply le_trans _ (single_le_sum (fun j mem =>
      div_nonneg (by positivity) ((by decide : (0:ℚ) ≤ 1).trans (span j mem))) top)
    rw [show i-2+1=i-1 by omega,Nat.cast_sub (by omega),Nat.cast_one,sub_sub_cancel,div_one]
  calc
    _ ≤ ∑ j ∈ range (i-1), (2:ℚ)^(j+1) :=
      sum_le_sum (fun j mem => div_le_self (by positivity) (span j mem))
    _ ≤ (2:ℚ)^i := by
      have step := geom_sum_mul (2:ℚ) (i-1)
      simp only [pow_succ,← sum_mul]
      have eq : (2:ℚ)^(i-1)*2=2^i := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
      linarith

theorem exponential (big : 16 ≤ i) : 4*(i+1)^2 ≤ 2^(i-1) := by
  induction i,big using Nat.le_induction with
  | base => decide
  | succ n low ih =>
    rw [show n+1-1=n-1+1 by omega,pow_succ 2 (n-1)]
    nlinarith

theorem odd_size {x H A P : ℚ} (big : 16 ≤ x) (hp : 0 ≤ H) (small : H ≤ x)
    (low : 4*(x+1)^2 ≤ P) (price : P ≤ A) (high : A ≤ P*2) :
    -(P*2) ≤ H-1-(A-1)/(x+1)+(P*2)/(x+1)^2 ∧
    H-1-(A-1)/(x+1)+(P*2)/(x+1)^2 < 0 := by
  have live : 0 < x+1 := by linarith
  have pos : 1 ≤ P := by nlinarith
  have cost := div_le_self (by linarith : 0 ≤ A-1) (show 1 ≤ x+1 by linarith)
  constructor
  · linarith [show 0 ≤ P*2/(x+1)^2 by positivity]
  have enough : (H-1)*(x+1)^2+P*2 < (A-1)*(x+1) := by
    have one := mul_le_mul_of_nonneg_right small (sq_nonneg (x+1))
    have two := mul_le_mul_of_nonneg_left low (by linarith : 0 ≤ x-1)
    have three := mul_le_mul_of_nonneg_right price live.le
    linarith [sq_nonneg x,mul_le_mul_of_nonneg_right big (sq_nonneg (x+1))]
  field_simp
  linarith

theorem price_size (big : 16 ≤ i) (b : ℕ) :
    -((2:ℚ)^i) ≤ shortPrice b i ∧ shortPrice b i < 0 := by
  have large : (16:ℚ) ≤ i := by exact_mod_cast big
  obtain ⟨hp,hi⟩ := harmonic_size (i-1)
  obtain ⟨pay,cap⟩ := part_size (show 2 ≤ i by omega)
  have limit : harmonic (i-1) ≤ i := hi.trans (by exact_mod_cast Nat.sub_le i 1)
  have force : 4*((i:ℚ)+1)^2 ≤ 2^(i-1) := by exact_mod_cast exponential big
  have eq : (2:ℚ)^i=2^(i-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  rw [shortPrice]
  split
  · unfold evenPart
    constructor <;> nlinarith
  rw [oddPart,eq]
  rw [eq] at cap
  exact odd_size large hp limit force pay cap

end Stripes.Binary
