import Answers27

/-! A different exact record with *every* pattern lives close by. -/
noncomputable section
namespace Twist27
open New Quiet24 Real Finset
open scoped Classical
variable {q : ℕ} [NeZero q] {β H : ℝ} {S : Finset ℕ}

def jump (P : Parameters) : ℝ := log P.d / ((P.d:ℝ)^2 * ((P.d:ℝ)^2+1))

theorem jump_bound (P : Parameters) : 0 < jump P ∧ jump P < 1/(P.d:ℝ)^3 := by
  have gt := (Nat.one_lt_cast.mpr P.d_prime.one_lt : (1:ℝ)<P.d)
  have pos := zero_lt_one.trans gt
  have h := log_pos gt
  unfold jump
  constructor
  · positivity
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left (log_le_self pos.le) pos.le]

theorem step_once (P R : Parameters) (hq : P.q₀ = q) (ne : R.d ≠ P.d)
    (keep : ∀ j < P.d^2, lambdaKResidueClass R.d q j = lambdaKResidueClass P.d q j) :
    gap R q 1 (P.d^2+1) = gap P q 1 (P.d^2+1) + jump P := by
  have first : 0 < P.d^2 := pow_pos P.d_prime.pos _
  have pos : (0:ℝ) < P.d := by exact_mod_cast P.d_prime.pos
  rw [gap_eq,gap_eq,Nat.cast_one,at_one,at_one]
  suffices e : ramp P q ↑(P.d^2+1:ℕ) - ramp R q ↑(P.d^2+1:ℕ) = jump P by linarith only [e]
  have gt : (0:ℝ) < ↑(P.d^2+1:ℕ) := by positivity
  rw [expansion P gt le_rfl,expansion R gt le_rfl,←sum_sub_distrib,
    sum_eq_single_of_mem (P.d^2) (mem_Icc.mpr ⟨first,Nat.le_succ _⟩)]
  · rw [at_square P hq,isolated P hq R ne (dvd_pow_self _ (by decide : 2 ≠ 0)),zero_mul,sub_zero]
    push_cast
    rw [posPart_eq_self.mpr (sub_nonneg.mpr
      (one_div_le_one_div_of_le (by positivity) (by linarith))),jump]
    field_simp
    ring
  · intro n h diff
    by_cases early : n < P.d^2
    · rw [keep n early,sub_self]
    have endpt : n = P.d^2+1 := by have := (mem_Icc.mp h).2; omega
    rw [endpt,sub_self,posPart_zero,mul_zero,mul_zero,sub_self]

/-- At N=d²+1 all the alternative answers are still available at a single
nearby value, and at arbitrarily large auxiliary primes. -/
theorem next_door (P : Parameters) (hq : P.q₀ = q) (above : 1/2 < β) (H : ℝ)
    (ok : ∀ p ∈ S, P.d^2 ≤ p ∧ p.Prime ∧ p ≡ 1 [MOD q]) :
    answers q β H (P.d^2+1) S (gap P q 1 (P.d^2+1)+jump P) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro v
  obtain ⟨R,r,large,good,keep,_,w⟩ := extend P hq above H le_rfl ok v P.d
  exact ⟨R,r,good,step_once P R hq large.ne' keep,w⟩

theorem fragile (hq : 18480 ∣ q) (above : 1/2 < β) (H : ℝ)
    {ε : ℝ} (eps : 0 < ε) (k X : ℕ) :
    ∃ (P : Parameters) (S : Finset ℕ), P.q₀ = q ∧ X < P.d ∧ Clear q β H P ∧
      0 < jump P ∧ jump P < ε ∧ #S = k ∧
      (∀ p ∈ S, P.d^2+1 ≤ p ∧ p.Prime ∧ p ≡ 1 [MOD q]) ∧
      (answers q β H (P.d^2) S (gap P q 1 (P.d^2))).ncard = 2^k ∧
      (answers q β H (P.d^2+1) S (gap P q 1 (P.d^2+1))).ncard = 1 ∧
      (answers q β H (P.d^2+1) S (gap P q 1 (P.d^2+1)+jump P)).ncard = 2^k := by
  obtain ⟨U,h,_⟩ := Quiet24.silent hq 1 1
  obtain ⟨m,large⟩ := exists_nat_gt (1/ε)
  obtain ⟨P,e,l,good,_⟩ := clone U h above H (max X m)
  obtain ⟨S,size,ok,early,late⟩ := transition P e above good k
  have small : 1/ε < (P.d:ℝ) := large.trans (Nat.cast_lt.mpr ((le_max_right ..).trans_lt l))
  have cube : (P.d:ℝ) ≤ (P.d:ℝ)^3 := by
    exact_mod_cast (by simpa using Nat.pow_le_pow_right P.d_prime.pos (by decide : 1 ≤ 3) : P.d ≤ P.d^3)
  have pos : (0:ℝ) < P.d := Nat.cast_pos.mpr P.d_prime.pos
  have low : jump P < ε := (jump_bound P).2.trans ((div_lt_iff₀ (by positivity : (0:ℝ)<(P.d:ℝ)^3)).mpr
    (by linarith only [(div_lt_iff₀ eps).mp (small.trans_le cube)]))
  refine ⟨P,S,e,(le_max_left ..).trans_lt l,good,(jump_bound P).1,low,size,ok,early,late,?_⟩
  have ok' (p : ℕ) (hp : p ∈ S) := And.intro (Nat.le_of_succ_le (ok p hp).1) (ok p hp).2
  rw [next_door P e above H ok',Set.ncard_univ,Nat.card_eq_fintype_card]
  simp [size]

end Twist27
end
