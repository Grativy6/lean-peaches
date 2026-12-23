import GapReduction

noncomputable section
namespace Stripes.Center
open Finset

variable {a k b q m D i : ℕ} {C γ : ℤ}

theorem tau_digits (b q : ℕ) (small : b < 2^q) :
    τ b = ∑ j ∈ Ico 1 (q+1), if 2^j ≤ b%2^j+b%2^j then 1 else 0 := by
  have bound : Nat.log 2 (2*b) < q+1 := by
    by_cases z : b=0
    · simp [z]
    apply Nat.log_lt_of_lt_pow (by omega)
    rw [pow_succ]
    omega
  rw [τ,Nat.factorization_choose Nat.prime_two (by omega) bound,card_filter,
    show 2*b-b=b by omega]

theorem tau_high (small : b < 2^q) : τ (b+2^q)=τ b+1 := by
  have fit : b+2^q < 2^(q+1) := by rw [pow_succ];omega
  rw [tau_digits b q small,tau_digits _ (q+1) fit,sum_Ico_succ_top (by omega),
      Nat.mod_eq_of_lt fit,ite_eq_left (by rw [pow_succ];omega : 2^(q+1) ≤ b+2^q+(b+2^q))]
  congr 1
  apply sum_congr rfl
  intro j hj
  have ge : j ≤ q := Nat.le_of_lt_succ (mem_Ico.mp hj).2
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow _ ge),add_zero,Nat.mod_mod]

theorem weight_from_turn {B : ℕ} (test : Tests (2*B+1) k C i γ)
    (depth : 2*B+1 < 2^i) (high : Exact (Offset k (2*B+1)) i) :
    C=(2*(B:ℤ)+1)+i-1-τ B := by
  have pos : 0 < i := by
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad] at depth
    omega
  have eq := high.unique (odd_offset test.low)
  have enough : i-1 ≤ (k-B).factorization 2 := by omega
  have dv := (Nat.prime_two.pow_dvd_iff_le_factorization
    (by have := test.low;omega : k-B ≠ 0)).mpr enough
  have small : B < 2^(i-1) := by
    rw [show i=i-1+1 by omega,pow_succ] at depth
    omega
  have cost := (near_exact dv small test.low).unique ((weight test.low).div high)
  have := test.constant
  omega

/-- The constant sits within two digits of the cubic. This comparison
    also records the parity effect of each additional high bit. -/
theorem parity_window {a B : ℕ} (g : Gap a (2*b+1) q m D)
    (test : Tests a k C i γ) (near : 2^m ∣ k-b)
    (late : 6*D < i) (within : q ≤ D)
    (third : Exact (moment a k 3) γ) (odd : a=2*B+1) :
    Exact (Offset k a) i ∧
    C-(3*i+γ)=((a:ℤ)-(2*b+1))+2*q-2*i-((τ B:ℤ)-τ b) := by
  have dist := offset_cost test.low
  obtain ⟨eq,h⟩ := forced_turn g test near (by omega) within third dist
  rw [eq] at dist
  have tall := g.tall
  have bound := tall.trans_le (Nat.pow_le_pow_right (by decide) (by
    have := g.early
    omega : D+1 ≤ i))
  subst a
  have size := weight_from_turn test bound dist
  exact ⟨dist,by omega⟩

theorem one_high_bit (g : Gap (2*b+1+2^(q+1)) (2*b+1) (q+1) m D)
    (test : Tests (2*b+1+2^(q+1)) k C i γ) (near : 2^m ∣ k-b)
    (late : 6*D < i) (within : q+1 ≤ D)
    (third : Exact (moment (2*b+1+2^(q+1)) k 3) γ) :
    C=3*i+γ+1 ∧ i=2^q+q := by
  have small : b < 2^q := by
    have upper := g.cut.trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (show m ≤ q by have := g.early;omega)))
    rw [pow_succ 2 q] at upper
    omega
  have shape : 2*b+1+2^(q+1)=2*(b+2^q)+1 := by rw [pow_succ];omega
  have charge := (parity_window g test near late within third shape).2
  rw [tau_high small,pow_succ] at charge
  have lo := test.price
  have hi := test.limit
  omega

/-- Once the constant lies strictly above the cubic, the quadratic
    must meet the cubic at its price. -/
theorem second_exact (test : Tests a k C i γ)
    (dist : Exact (Offset k a) i) (high : C > 3*i+γ)
    (mixedCost : Exact (mixed a k (2*k+1)) γ) :
    Exact (moment a k 2) ((i:ℤ)+γ) := by
  have hi := central_dominates test.low test.large
  rw [← test.constant] at hi
  have pole := (weight test.low).div dist
  rw [← test.constant] at pole
  have exactSq := dist.sq.mul mixedCost
  have price : Exact (Offset k a*moment a k 2) (2*i+γ) := by
    have bill := exactSq.add
      (((pole.high.of_le (show 2*(i:ℤ)+γ+1 ≤ C-i by omega)).add (test.linear.of_le (by omega))).sub
        (hi.of_le (by omega)))
    have eq := shift test.low (by omega : k < 2*k+1)
    change moment (2*k+1) k 1 =
      (w k a:ℚ)/Offset k a + moment a k 1 -
      Offset k a*moment a k 2 + (Offset k a)^2*mixed a k (2*k+1) at eq
    rw [eq] at bill
    convert bill using 1
    ring
  have ne := right_ne_zero_of_mul price.ne
  exact ⟨ne,by
    have h := price.eq
    rw [padicValRat.mul dist.ne ne,dist.eq] at h
    omega⟩

end Stripes.Center
