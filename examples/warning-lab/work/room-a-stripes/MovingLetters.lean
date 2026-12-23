import FiveConsecutive
import PositiveSum

noncomputable section
namespace Stripes.BorrowTime
open Center Density Frequency Finset Run Seeds Reentry Moments Window.Settling Lifted Reflection

variable {A a n b x y k l z e m q i j r u t C D W : ℕ} {β : ℤ}

open Locator

def distance (a : ℕ) := 2^40-a-1

theorem never_zero (base : a=138 ∨ a=394 ∨ a=650) (k : ℕ) :
    alternating (distance a) k≠0 := by
  have high : 1 ≤ distance a := by unfold distance;omega
  intro zero
  have eq := Locator.interchange (distance a) k
  rw [zero,mul_zero] at eq
  exact mul_ne_zero (by simp : (-1:ℚ)^k≠0) (Locator.sum_pos high _).ne' eq.symm

/-- For fixed k below the address the ordinary negative-argument
    sum differs by a quantity whose order grows with n. -/
theorem near_negative (p : Prefix A a n) (before : k < A) :
    High (moment A k 1 + alternating (distance a) k)
      ((n:ℤ)-2*Nat.log 2 (k+distance a+1)) := by
  have prices := p.limits
  have shift : A+distance a+1=2^n := by unfold distance;omega
  have ord (j : ℕ) (le : j ≤ k) :
      ∃ u ≤ Nat.log 2 (k+distance a+1),
        Exact ((j:ℚ)+distance a+1) (u:ℤ) ∧ Exact ((A:ℚ)-j) (u:ℤ) := by
    let t := j+distance a+1
    have pos : 0 < t := by unfold t;omega
    have small : k+distance a+1 < 2^n := by omega
    have hi := Nat.log_lt_of_lt_pow (by omega : k+distance a+1 ≠ 0) small
    have low : t.factorization 2 ≤ Nat.log 2 t :=
      Nat.le_log_of_pow_le (by decide) (Nat.ordProj_le 2 pos.ne')
    have next := Nat.log_mono_right (b:=2) (show t ≤ k+distance a+1 by unfold t;omega)
    have val : Exact ((j:ℚ)+distance a+1) (t.factorization 2) := by
      rw [show (j:ℚ)+distance a+1=(t:ℚ) by simp [t]]
      exact ⟨by exact_mod_cast pos.ne',nat_cost _⟩
    have neg : Exact (-((j:ℚ)+distance a+1)) (t.factorization 2) :=
      ⟨neg_ne_zero.mpr val.ne,by rw [padicValRat.neg,val.eq]⟩
    have power : Exact ((2:ℚ)^n) n := by simpa using pow_cost n 1
    refine ⟨_,low.trans next,val,?_⟩
    have cast : (A:ℚ)+distance a+1=2^n := by exact_mod_cast shift
    convert neg.add (power.high.of_le (by omega)) using 1
    linear_combination cast
  rw [with_pole _ _ 1 (by decide),alternating,← sum_add_distrib]
  apply High.sum
  intro j h
  have le := mem_range_succ_iff.mp h
  obtain ⟨u,cheap,left,right⟩ := ord j le
  have power : Exact ((2:ℚ)^n) n := by simpa using pow_cost n 1
  have cast : (A:ℚ)+distance a+1=2^n := by exact_mod_cast shift
  have sum : ((j:ℚ)+distance a+1)+(A-j)=2^n := by linear_combination cast
  rw [pow_one,div_add_div _ _ right.ne left.ne,mul_comm ((A:ℚ)-j) (w k j:ℚ),← mul_add,sum]
  exact (((weight le).mul power).div (right.mul left)).high.of_le (by omega)

theorem fixed_bound (p : Prefix A a n) (h : Readable a r n x)
    (small : x%2^n=k) (below : k < A) :
    (n:ℤ) ≤ padicValRat 2 (alternating (distance a) k)+2*Nat.log 2 (k+distance a+1)+2 := by
  have late := p.old
  have same : x%2^n=k%2^n := by rw [← small,Nat.mod_mod]
  have parity := parity_of_mod (by omega) same
  have step := (p.dominant.precision parity (by omega : 1 ≤ n)).mpr same
  have early := h.hit
  rw [← p.eq] at early
  have val := step.add (early.of_le (by omega))
  rw [sub_add_cancel] at val
  have high := ((near_negative p below).of_le (by omega :
    (n:ℤ)-2*Nat.log 2 (k+distance a+1)-2 ≤ _)).sub (val.of_le (by omega))
  rw [add_sub_cancel_left] at high
  have := high.resolve_left (never_zero p.base k)
  omega

end Stripes.BorrowTime
