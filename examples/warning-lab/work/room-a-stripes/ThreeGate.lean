import FutureLoss
import BinomialPrefix

noncomputable section
namespace Stripes.Three
open Density Frequency Window.Settling

variable {A a d i p k r q t : ℕ}

/-- The index cannot increase along a fixed ordinary address. -/
theorem inherited (lo : a < 2^d) (past : 4 ≤ d) (le : d ≤ i) (k : ℕ) :
    symbol k a i ≤ symbol k a d := by
  induction i,le using Nat.le_induction with
  | base => exact le_rfl
  | succ n ge ih =>
    have small := lo.trans_le (Nat.pow_le_pow_right (by decide) ge)
    have right := positive_right small (past.trans ge) k
    have eq := symbol_balance k small
    have mono : size k a (n+1)+size k (a+2^n) (n+1) ≤ size k a n := Stripes.split _ _ _
    omega

/-- This uses the two-bit index cap as a hypothesis. -/
theorem at_birth (lo : A < 2^d) (past : 4 ≤ d)
    (later : A+2^d < 2^i) (large : 3 ≤ symbol k (A+2^d) i)
    (cap : symbol k A d ≤ 2) :
    Seed k A d ∧ symbol k (A+2^d) (d+1)=3 ∧ loss (cleared k) A d=0 := by
  have next : d+1 ≤ i := by
    by_contra! early
    have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : i ≤ d)
    omega
  have high := large.trans (inherited (by rw [pow_succ];omega : A+2^d < 2^(d+1))
    (by omega) next k)
  have eq := symbol_balance k lo
  have mono : size k A (d+1)+size k (A+2^d) (d+1) ≤ size k A d := Stripes.split _ _ _
  refine ⟨⟨lo,by omega,by omega⟩,by omega,?_⟩
  change size k A d-(size k A (d+1)+size k (A+2^d) (d+1))=0
  omega

theorem six_cost (past : 72 ≤ d) : (6*d+1)*(d+1) < 2^d := by
  induction d,past using Nat.le_induction with
  | base => decide
  | succ n ge ih =>
    rw [pow_succ]
    apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_right ih (by decide : 0 < 2))
    nlinarith

theorem test_floor (lo : A < 2^d) (large : 2^72 ≤ A+2^d) (later : A+2^d < 2^i)
    (zero : symbol k (A+2^d) (i+1)=0) :
    72 ≤ d ∧ 6*d < i ∧ 3*d < i-3*d ∧ d+4 < 2*i-3*d := by
  have high : A+2^d < 2^(d+1) := by rw [pow_succ];omega
  have start : 72 ≤ d := by
    by_contra! early
    have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : d+1 ≤ 72)
    omega
  have bits := Nat.log_lt_of_lt_pow (by omega : A+2^d ≠ 0) high
  have short := (symbol_small (by rw [pow_succ];omega : A+2^d < 2^(i+1)) zero).2
  have deep : 6*d < i := by
    by_contra! bad
    have le : (i+1)*(Nat.log 2 (A+2^d)+1) ≤ (6*d+1)*(d+1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have := six_cost start
    omega
  exact ⟨start,deep,by omega,by omega⟩

theorem next_scale (big : 9 ≤ r) (wide : 2^r+r ≤ q) (shape : 2^q ≤ 2*d) :
    521 ≤ q ∧ 2^520 ≤ d := by
  have := Nat.pow_le_pow_right (by decide : 0<2) big
  have bound : 521 ≤ q := by omega
  have := Nat.pow_le_pow_right (by decide : 0<2) bound
  omega

/-- In the central case a quadratic cancellation forces a precise
    difference from the central word. -/
theorem central_digit {z : ℤ} (vanish : 8 ∣ 5*z-1) : OrderTwo 2 (z-1) :=
  ⟨by norm_num;omega,by norm_num;omega⟩

/-- The surviving high-block correction toggles exactly one bit.
    Here Z represents the product before that correction. -/
def Toggle (Z : ℤ) (t : ℕ) : Prop :=
  (2:ℤ)^(t+2) ∣ 1-Z*(1+2^(t+1))

theorem mismatch {Z : ℤ} (matchBit : Toggle Z t) : OrderTwo (t+1) (1-Z) := by
  have h : (2:ℤ)^(t+1) ∣ 1-Z := by
    have h0 := dvd_trans (pow_dvd_pow (2:ℤ) (show t+1 ≤ t+2 by omega)) matchBit
    convert dvd_add h0 (dvd_mul_left ((2:ℤ)^(t+1)) Z) using 1
    ring
  refine ⟨h,fun high => ?_⟩
  have diff := dvd_sub high matchBit
  rw [show 1-Z-(1-Z*(1+2^(t+1)))=2^(t+1)*Z by ring,pow_succ,
    mul_dvd_mul_iff_left (by positivity : (2:ℤ)^(t+1)≠0)] at diff
  have odd := dvd_trans (dvd_pow_self (2:ℤ) (by omega : t+1≠0)) h
  omega

theorem unique_gap {Z W : ℤ} (one : Toggle Z t) (two : Toggle W p)
    (same : (2:ℤ)^(min t p+2) ∣ W-Z) : t=p := by
  have go {T L : ℤ} {u v : ℕ} (a : Toggle T u) (b : Toggle L v)
      (lt : u < v) (equal : (2:ℤ)^(u+2) ∣ L-T) : False := by
    have hi := dvd_trans (pow_dvd_pow (2:ℤ) (by omega : u+2 ≤ v+1)) (mismatch b).lower
    apply (mismatch a).upper
    simpa using dvd_add hi equal
  rcases lt_trichotomy t p with lt|eq|gt
  · rw [min_eq_left lt.le] at same
    exact (go one two lt same).elim
  · exact eq
  · rw [min_eq_right gt.le] at same
    exact (go two one gt (by simpa using dvd_neg.mpr same)).elim

end Stripes.Three
