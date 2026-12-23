import FixedTransport

noncomputable section
namespace Stripes.Fixed
open Center Polynomial SquareTest Finset

variable {m i n j b B U σ : ℕ} {x : ℚ} {P : ℚ[X]} {h : ℤ}

def initialCut (n m : ℕ) := 8*(n+1)*m

structure Large (n σ i m : ℕ) : Prop where
  logs : 2^(16*(n+1)^2) ≤ m
  scaled : 2*σ < m
  old : i ≤ m
  span : 16*(n+1)+5 ≤ m

theorem eventually_large (n σ i : ℕ) :
    ∃ T, ∀ m ≥ T, Large n σ i m := by
  refine ⟨max (max (2^(16*(n+1)^2)) (2*σ+1)) (max i (16*(n+1)+5)),?_⟩
  intro m high
  constructor <;> omega

theorem square_pow (large : 4 ≤ m) : m^2 ≤ 2^m := by
  induction m,large using Nat.le_induction with
  | base => decide
  | succ j low ih =>
    rw [pow_succ (2:ℕ) j]
    nlinarith only [low,ih]

theorem Large.cover (_big : Large n σ i m) : m ≤ initialCut n m := by
  unfold initialCut
  exact Nat.le_mul_of_pos_left _ (by omega)

theorem Large.below (big : Large n σ i m) :
    2*(initialCut n m+2*m) < 2^m := by
  have lim := big.span
  have step := Nat.mul_lt_mul_of_pos_right
    (show 16*(n+1)+4 < m by omega) (show 0<m by omega)
  apply lt_of_lt_of_le _ (square_pow (by omega))
  unfold initialCut
  nlinarith only [step]

theorem Large.game (big : Large n σ i m) (top : initialCut n m ≤ j) :
    16*(n+1)^2 ≤ Nat.log 2 j ∧ (Nat.log 2 j)^2 ≤ j := by
  have start := big.cover.trans top
  have low := Nat.le_log_of_pow_le (by decide : 1 < 2) (big.logs.trans start)
  have extra : 1 ≤ (n+1)^2 := Nat.succ_le_of_lt (by positivity)
  have enough : 4 ≤ Nat.log 2 j := by omega
  exact ⟨low,(square_pow enough).trans (Nat.pow_log_le_self _ (by have := big.scaled;omega))⟩

theorem Large.geometric (big : Large n σ i m) (width : (m:ℤ) ≤ h+σ) :
    ((n:ℤ)+1)*Nat.log 2 (initialCut n m) < h := by
  obtain ⟨low,high⟩ := big.game le_rfl
  let r := Nat.log 2 (initialCut n m)
  have lim : 16*(n+1)^2*r ≤ 8*(n+1)*m :=
    (Nat.mul_le_mul_right r low).trans (by rw [← sq];exact high)
  have out : 2*((n+1)*r) ≤ m := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 8*(n+1))
    convert lim using 1
    ring
  have size : 2*(((n:ℤ)+1)*r) ≤ m := by exact_mod_cast out
  have := big.scaled
  change ((n:ℤ)+1)*r < h
  omega

theorem Large.expensive (big : Large n σ i m) (top : initialCut n m < j) :
    2*n*m+n*(Nat.log 2 j+1) ≤ j/2 := by
  obtain ⟨low,high⟩ := big.game top.le
  let r := Nat.log 2 j
  have step : 8*n ≤ r := by unfold r;nlinarith only [low]
  have h := Nat.mul_le_mul_right r step
  have budget : 4*(n*(r+1)) ≤ j := by
    change r^2 ≤ j at high
    nlinarith only [h,high,step]
  unfold initialCut at top
  change 2*n*m+n*(r+1) ≤ j/2
  nlinarith only [top,budget,Nat.lt_mul_div_succ j (by decide : 0<2)]

theorem omitted (cost : Costs P 0 0) (start : P.coeff 0=(b:ℚ))
    (ok : Large n σ i m) (top : initialCut n m < j)
    (point : High x 0) (bound : h ≤ 2*(m:ℤ)) :
    High ((cut n (term P i σ n j)).eval x) (n*h) := by
  have hi := ok.old.trans ok.cover
  have large : i < j := hi.trans_lt top
  obtain ⟨d,le,exactD⟩ := natural_difference large.ne'
  rw [max_eq_left large.le] at le
  have pay : Exact (offset i σ j) ((d:ℤ)-σ) := exactD.div (exact_two _)
  rw [term,ite_eq_right large.ne',cut_eval]
  apply High.sum
  intro v hv
  have cheap := mem_range_succ_iff.mp hv
  have factor := (pole_cost ((heavy cost start j).relax le_rfl
    (by omega : (1:ℤ) ≤ ↑(Nat.log 2 j+1:ℕ))) pay (by omega) n) v
  have small := mul_le_mul_of_nonneg_left bound (Int.natCast_nonneg n)
  have rest := mul_le_mul_of_nonneg_right (by omega : (v:ℤ) ≤ n)
    (Int.natCast_nonneg (Nat.log 2 j+1))
  have price : (2:ℤ)*n*m+n*↑(Nat.log 2 j+1:ℕ) ≤ ↑(j/2:ℕ) := by
    exact_mod_cast ok.expensive top
  apply (factor.mul (power_high point v)).of_le
  linarith only [small,rest,price]

theorem common_read (cost : Costs P 0 0) (start : P.coeff 0=(b:ℚ))
    (ok : Large n σ i m) (top : initialCut n m ≤ U) (point : High x 0)
    (bound : h ≤ 2*(m:ℤ)) (first : High ((test P i σ n (initialCut n m)).eval x) (n*h)) :
    High ((test P i σ n U).eval x) (n*h) := by
  rw [test,cut_sum,eval_finsetSum] at first ⊢
  apply shift_high (y:=∑ j ∈ range (initialCut n m+1), (cut n (term P i σ n j)).eval x) _ first
  rw [← sum_sdiff_eq_sub (range_mono (show initialCut n m+1 ≤ U+1 by omega))]
  apply High.sum
  intro j mem
  have above := (mem_sdiff.mp mem).2
  rw [mem_range_succ_iff] at above
  exact omitted cost start ok (by omega) point bound

end Stripes.Fixed
