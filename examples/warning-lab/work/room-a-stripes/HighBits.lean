import Harmless

noncomputable section
namespace Stripes.Center
open Finset Density Window.Settling

variable {k a b q m D i t n : ℕ} {c γ : ℤ}

theorem mixed_mod (low : b < 2^q) (t n : ℕ) :
    (b+2^q*t)%2^(q+n)=b+2^q*(t%2^n) := by
  have eq : t ≡ t%2^n [MOD 2^n] := by simp [Nat.ModEq]
  have ok := (eq.mul_left' (2^q)).add_left b
  have above := Nat.mul_le_mul_left (2^q) (show t%2^n+1 ≤ 2^n from Nat.mod_lt _ (Nat.two_pow_pos _))
  rw [Nat.mul_add,mul_one] at above
  rw [pow_add,ok, Nat.mod_eq_of_lt (by omega : b+2^q*(t%2^n) < 2^q*2^n)]

theorem carry_shift (low : b < 2^q) (t : ℕ) (pos : 1 ≤ n) :
    2^(q+n) ≤ (b+2^q*t)%2^(q+n)+(b+2^q*t)%2^(q+n) ↔ 2^n ≤ t%2^n+t%2^n := by
  rw [mixed_mod low,pow_add]
  have dv : 2 ∣ 2^n := dvd_pow_self _ (by omega : n ≠ 0)
  constructor
  · intro hit
    by_contra! bad
    have h := Nat.mul_le_mul_left (2^q) (show t%2^n+t%2^n+2 ≤ 2^n by omega)
    rw [mul_add,mul_add] at h
    omega
  · intro hit
    have h := Nat.mul_le_mul_left (2^q) hit
    rw [mul_add] at h
    omega

/-- Counting the binary digits of two disjoint blocks is additive. -/
theorem tau_blocks (low : b < 2^q) (t : ℕ) : τ (b+2^q*t) = τ b+τ t := by
  let n := t.log2+1
  have top : t < 2^n := Nat.lt_log2_self
  have val : b+2^q*t < 2^(q+n) := by
    have h := Nat.mul_le_mul_left (2^q) (show t+1 ≤ 2^n from top)
    rw [mul_add,mul_one] at h
    rw [pow_add]
    omega
  rw [tau_digits _ _ val,tau_digits _ _ low,tau_digits _ _ top,
      ← sum_Ico_consecutive _ (show 1 ≤ q+1 by omega) (by omega)]
  congr 1
  · apply sum_congr rfl
    intro j hj
    have short := Nat.pow_dvd_pow 2 (by have := (mem_Ico.mp hj).2;omega : j ≤ q)
    have rem : (b+2^q*t)%2^j=b%2^j := by
      rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left short _),add_zero,Nat.mod_mod]
    rw [rem]
  · rw [show q+1=1+q by omega,show q+n+1=n+1+q by omega,← sum_Ico_add]
    apply sum_congr rfl
    intro j hj
    exact if_congr (carry_shift low _ (mem_Ico.mp hj).1) rfl rfl

/-- With an odd number of high one-bits the apparent exceptional
    split is harmless. The low part can have arbitrary binary shape. -/
theorem odd_block (g : Gap a (2*b+1) (q+1) m D) (shape : a=2*b+1+2^(q+1)*t)
    (odd : Odd (τ t)) (test : Tests a k c i γ) (near : 2^m ∣ k-b)
    (late : 6*D < i) (within : q+1 ≤ D) (third : Exact (moment a k 3) γ)
    (lo : a < 2^i) (top : symbol k a i=3) (left : symbol k a (i+1)=0)
    (bridge : DigitBridge k a i c γ) :
    Exact (Offset k a) i ∧ 2*i+τ t+1=2^(q+1)*t+2*(q+1) ∧
      symbol k (a+2^i) (i+1)=2 ∧ loss (cleared k) a i=2 := by
  have small : b < 2^q := by
    have upper := g.cut.trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (show m ≤ q by have := g.early;omega)))
    rw [pow_succ 2 q] at upper
    omega
  have eq : a=2*(b+2^q*t)+1 := by rw [shape,pow_succ];ring
  obtain ⟨step,charge⟩ := parity_window g test near late within third eq
  have price := test.price
  have limit := test.limit
  rw [tau_blocks small] at charge
  have mass : a=2*b+1+2*(2^q*t) := by rw [shape,pow_succ];ring
  obtain ⟨w,hw⟩ := odd
  have tall := g.early
  have cost : c=3*i+γ+1 := by omega
  have depth : 2*i+τ t+1=2^(q+1)*t+2*(q+1) := by rw [pow_succ];ring_nf at mass ⊢;omega
  have h := mixed_order g test.low near
  rw [← (forced_turn g test near (by omega) within third step).2] at h
  have second := second_exact test step (by omega) h
  exact ⟨step,depth,harmless lo (by omega) top left cost second bridge⟩

end Stripes.Center
