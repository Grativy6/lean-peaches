import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic

/-! # Detecting an isolated denominator in a reciprocal-cell sum

At address p the summation-by-parts formula sees the jump in the numerator.
If p occurs in no other denominator, a unit jump has norm p in the complete
rational bill. The certificate speaks about equality in a finite window. -/

namespace CleanPeaches.IsolatedPrime
open Finset

def charge (f : ℕ → ℚ) (W : ℕ) : ℚ :=
  ∑ i ∈ range W, f (i+1) / (((i : ℚ)+1)*(i+2))

private def jumpTerm (f : ℕ → ℚ) (j : ℕ) := (f j - f (j-1)) / (j : ℚ)

private theorem by_parts (f : ℕ → ℚ) (h0 : f 0 = 0) (W : ℕ) :
    charge f W = (∑ j ∈ range (W+1), jumpTerm f j) - f W/((W : ℚ)+1) := by
  induction W with
  | zero => simp [charge,jumpTerm,h0]
  | succ W ih =>
    rw [show charge f (W+1) = charge f W + f (W+1)/(((W : ℚ)+1)*(W+2))
          from sum_range_succ .., ih, sum_range_succ (jumpTerm f) (W+1)]
    simp only [jumpTerm, Nat.add_sub_cancel, Nat.cast_add_one]
    field_simp
    ring

theorem not_dvd_below_twice {p j : ℕ} (hj : 0 < j) (lt : j < 2*p) (ne : j ≠ p) :
    ¬p ∣ j := by
  rintro ⟨t,rfl⟩
  cases t with
  | zero => simp at hj
  | succ t =>
    cases t with
    | zero => simp at ne
    | succ t =>
      apply (not_le_of_gt lt)
      simpa only [Nat.mul_comm p 2] using Nat.mul_le_mul_left p (show 2 ≤ t.succ.succ by omega)

variable {p : ℕ} [Fact p.Prime]

/-- A uniquely large p-adic summand determines the norm of a finite sum. -/
theorem isolated {ι : Type*} [DecidableEq ι] (s : Finset ι) (g : ι → ℚ) {i : ι} (hi : i ∈ s)
    (at_i : padicNorm p (g i) = p) (rest : ∀ j ∈ s.erase i, padicNorm p (g j) ≤ 1) :
    padicNorm p (∑ j ∈ s, g j) = p := by
  have small := padicNorm.sum_le' rest zero_le_one
  have big : 1 < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [← sum_erase_add s g hi, padicNorm.add_eq_max_of_ne (by linarith only [small,big,at_i]),
    at_i, max_eq_right (small.trans big.le)]

/-- The prime lies inside 1,…,W and above half of W+1. All cell values are
p-integral, and the jump at p is a unit. Exactly one factor p survives in the
reduced denominator, as expressed by the norm equality. -/
theorem norm_charge {f : ℕ → ℚ} {W : ℕ} (inside : p ≤ W) (onlyOne : W+1 < 2*p)
    (h0 : f 0 = 0) (values : ∀ k ≤ W, padicNorm p (f k) ≤ 1)
    (unitJump : padicNorm p (f p-f (p-1)) = 1) : padicNorm p (charge f W) = p := by
  have at_p : padicNorm p (jumpTerm f p) = p := by
    rw [jumpTerm, padicNorm.div, unitJump, padicNorm.padicNorm_p_of_prime]
    simp
  have other (j : ℕ) (hm : j ∈ (range (W+1)).erase p) : padicNorm p (jumpTerm f j) ≤ 1 := by
    obtain ⟨ne,hj⟩ := mem_erase.mp hm
    by_cases zero : j = 0
    · simp [zero,jumpTerm]
    · have le : j ≤ W := by simpa using hj
      have unit := (padicNorm.nat_eq_one_iff (p := p) j).2
        (not_dvd_below_twice (Nat.pos_of_ne_zero zero) (by omega) ne)
      rw [jumpTerm, padicNorm.div, unit, div_one]
      exact padicNorm.sub.trans (max_le (values _ le) (values _ (by omega)))
  have hsum := isolated (range (W+1)) (jumpTerm f) (mem_range.mpr (by omega)) at_p other
  have endpoint : padicNorm p (f W/((W : ℚ)+1)) ≤ 1 := by
    have u := (padicNorm.nat_eq_one_iff (p := p) (W+1)).2
      (not_dvd_below_twice (by omega) onlyOne (by omega))
    rw [Nat.cast_add_one] at u
    simpa only [padicNorm.div, u, div_one] using values W le_rfl
  have big : 1 < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [by_parts f h0, sub_eq_add_neg, padicNorm.add_eq_max_of_ne (by
    rw [padicNorm.neg, hsum]; linarith only [endpoint,big]), hsum, padicNorm.neg,
    max_eq_left (endpoint.trans big.le)]

theorem dvd_den {x : ℚ} (large : 1 < padicNorm p x) : p ∣ x.den := by
  by_contra no
  have u := (padicNorm.nat_eq_one_iff (p := p) x.den).2 no
  have id := congrArg (padicNorm p) (Rat.den_mul_eq_num x)
  rw [padicNorm.mul, u, one_mul] at id
  rw [id] at large
  exact (not_lt_of_ge (padicNorm.of_int x.num)) large

/-- A prime in the upper half after rounding the endpoint, excluding W+1 itself. -/
theorem upper_prime {W : ℕ} (large : 4 ≤ W) :
    ∃ p : ℕ, p.Prime ∧ p ≤ W ∧ W+1 < 2*p := by
  let n := (W+1)/2
  have hn : 2 ≤ n := by dsimp [n]; omega
  obtain ⟨p,hp,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  have ne : p ≠ 2*n := by
    intro h
    have d : 2 ∣ p := ⟨n,h⟩
    rcases (Nat.dvd_prime hp).mp d with bad|two <;> omega
  exact ⟨p,hp,by dsimp [n] at *; omega,by dsimp [n] at *; omega⟩

end CleanPeaches.IsolatedPrime
