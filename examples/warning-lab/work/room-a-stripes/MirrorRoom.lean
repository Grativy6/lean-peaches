import BinomialRoom
import MirrorLaw

namespace Stripes.Mirror
open Lift Window.K

theorem half_price {q : ℕ} (large : 32 ≤ q) :
    (q+1)*(4*(2*q+1)+1) ≤ 2^(q/2) := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    by_cases low : q < 34
    · interval_cases q <;> decide
    have le := ih (q-2) (by omega) (by omega)
    rw [show q/2=(q-2)/2+1 by omega,pow_succ]
    apply le_trans _ (Nat.mul_le_mul_right 2 le)
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 34 ≤ q)
    rw [show 34+u-2=32+u by omega]
    nlinarith [Nat.zero_le (u^2)]

/-- One bound for every sufficiently large even two-bit row. -/
theorem room_above {q j : ℕ} (large : 32 ≤ q) (even : 2 ∣ j) (small : j ≤ q)
    {b : ℕ} (proper : b < 2^q+j) :
    ¬2^(2^q) ∣ ways (2^q+j) b := by
  let P := 2^(q/2)
  have lo : 0 < P := Nat.two_pow_pos _
  have mid : P^2 ≤ 2^q := by
    unfold P
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have high : 2^q ≤ 2*P^2 := by
    unfold P
    rw [← pow_mul,← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have avail : (q+1)*(4*(2*q+1)+1) ≤ P := half_price large
  have bigger : q < 2^q := Nat.lt_two_pow_self
  refine row_bound (P:=P) (M:=2*q+1) (p:=q+1)
    (dvd_add (dvd_pow_self _ (by omega : q≠0)) even) lo ?_ ?_ ?_ (by omega) (by omega) b proper
  · rw [pow_succ];omega
  · have := Nat.mul_le_mul_left (2^q) (by omega : 2 ≤ 2*q+1)
    exact le_trans (by omega) (Nat.mul_le_mul_right (2*q+1) high)
  · apply le_trans _ mid
    calc
      _ ≤ (q+1)*(4*P*(2*q+1)+P) := by gcongr; omega
      _ = (q+1)*(4*(2*q+1)+1)*P := by ring
      _ ≤ P^2 := by rw [pow_two];exact Nat.mul_le_mul_right _ avail

/-- The equation for a two-bit seed reduces to one integer threshold.
    The strict bound rules out a second possible depth. -/
theorem forced_order {u t T : ℕ} (short : t < T)
    (matchBits : u ≠ t → T+u ≤ 2*min u t) : u=t := by
  by_contra ne
  have := matchBits ne
  omega

theorem depth_bounds {r q j t d ε : ℕ} (large : 2 ≤ j) (room : j+r ≤ q)
    (low : q ≤ t) (short : t+2*j < 2^q+q) (bit : ε ≤ 1)
    (depth : 2*d+ε=2^q+t+q) :
    t < d+ε-j ∧ q+2 ≤ d ∧ d+j+1 ≤ 2^q+q ∧
    d-q-r+2 ≤ 2^q-r := by
  have bound : q < 2^q := Nat.lt_two_pow_self
  omega

end Stripes.Mirror
