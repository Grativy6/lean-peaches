import FirstBits

noncomputable section
namespace Threshold
open Carry FirstReturn OneBit FirstBits Rhythm Ledger

/-- One comparison with a fixed mark on the unit interval. -/
def lamp (t b : ℝ) (n : ℕ) : Prop := t ≤ reserve b 0 n

theorem grid_test (k : ℕ) (j : ℤ) (b : ℝ) (n : ℕ) :
    lamp ((j:ℝ)/2^k) b n ↔
    j + (2:ℤ)^k * total b n ≤ total (2^k*b) n := by
  have e : reserve b 0 n = n*b-(total b n:ℝ) := by linarith [account b n]
  change (j:ℝ)/2^k ≤ reserve b 0 n ↔ _ ≤ ⌊(n:ℝ)*(2^k*b)⌋
  rw [div_le_iff₀ (by positivity : (0:ℝ)<2^k), e, Int.le_floor]
  push_cast
  constructor <;> intro h <;> linarith

theorem common_grid {k T n : ℕ} (cert : First slow fast k T)
    (short : T ≤ 8327) (before : n<T) {x y : ℝ}
    (hx : inWindow x) (hy : inWindow y) (j : ℤ) :
    lamp ((j:ℝ)/2^k) x n ↔ lamp ((j:ℝ)/2^k) y n := by
  have h := (cert.2.2.2.1 x y hx.1 hx.2 hy.1 hy.2 n before).2
  rw [grid_test,grid_test,h,same_prefix hx hy (n:=n) (by omega)]

theorem half_exact :
    (∀ x y : ℝ, inWindow x → inWindow y →
     ∀ n : ℕ, n<8327 → (lamp (1/2) x n ↔ lamp (1/2) y n)) ∧
      lamp (1/2) slow 8327 ∧ ¬lamp (1/2) fast 8327 := by
  refine ⟨?_,?_⟩
  · intro x y hx hy n hn
    simpa using common_grid first_01 le_rfl hn hx hy 1
  · norm_num [lamp,empty_start,slow,fast,hi,lo,bank,Int.fract]

theorem quarter_exact :
    (∀ x y : ℝ, inWindow x → inWindow y →
     ∀ n : ℕ, n<4930 → ∀ j : ℤ, (lamp (j/4) x n ↔ lamp (j/4) y n)) ∧
      ¬lamp (3/4) slow 4930 ∧ lamp (3/4) fast 4930 := by
  refine ⟨?_,?_⟩
  · intro x y hx hy n hn j
    convert common_grid first_02 (by decide) hn hx hy j using 1 <;> norm_num
  · norm_num [lamp,empty_start,slow,fast,hi,lo,bank,Int.fract]

/-- For the first pulse every cut on the 24-bit grid gives the same
    answer throughout the band. All coarser binary grids are contained
    in this one. At depth 25 a single comparison can split it. -/
theorem first_pulse :
    (∀ x y : ℝ, inWindow x → inWindow y →
     ∀ j : ℤ, (lamp ((j:ℝ)/2^24) x 1 ↔ lamp ((j:ℝ)/2^24) y 1)) ∧
      ¬lamp (17258753/33554432) slow 1 ∧ lamp (17258753/33554432) fast 1 := by
  refine ⟨?_,?_⟩
  · intro x y hx hy j
    exact common_grid first_24 (by decide) (by decide) hx hy j
  · norm_num [lamp,empty_start,slow,fast,hi,lo,bank,Int.fract]

/-- The comparator can be designed for any two different reserves.
    This does not pay for the instrument's resolution. -/
theorem tailored {x y : ℝ} {n : ℕ} (h : reserve x 0 n < reserve y 0 n) :
    ∃ t : ℝ, 0<t ∧ t<1 ∧ ¬lamp t x n ∧ lamp t y n := by
  have xl := (carry_bounds x n).1
  have yh := (carry_bounds y n).2
  refine ⟨(reserve x 0 n + reserve y 0 n)/2,?_,?_,?_,?_⟩
  · linarith
  · linarith
  · unfold lamp;linarith
  · unfold lamp;linarith

end Threshold
