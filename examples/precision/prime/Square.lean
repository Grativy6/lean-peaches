import Selector
import Tags

/-! The selected class is an involution distinct from 1. Its first
prime power in the measured class is the auxiliary prime's square. -/
namespace Twist27
open New Finset Real
noncomputable section
variable {q : ℕ} [NeZero q] {β H : ℝ}

theorem square (P : Parameters) (hq : P.q₀ = q) :
    ((P.d:ZMod q)^2 = 1) ∧ (P.d:ZMod q) ≠ 1 := by
  have div : q ∣ 2*(P.d+1) := hq ▸ P.q₀_dvd_and_not_dvd.1
  have e := seven P
  have cast := (ZMod.natCast_eq_zero_iff ..).mpr div
  push_cast at cast
  obtain ⟨k,hk⟩ := (Nat.odd_iff.mpr (by omega) : Odd P.d)
  have even : (P.d:ZMod q)-1 = 2*(k:ZMod q) := by rw [hk]; push_cast; ring
  constructor
  · apply sub_eq_zero.mp
    rw [show (P.d:ZMod q)^2-1=(P.d-1:ZMod q)*(P.d+1) by ring,even]
    linear_combination (k:ZMod q)*cast
  · intro c
    have cl := (ZMod.natCast_eq_natCast_iff P.d 1 q).mp (by simpa using c)
    have h8 : P.d % 8 = 1 :=
      cl.of_dvd ((show 8 ∣ 18480 by decide).trans (classData P hq).1)
    omega

theorem even_power (P : Parameters) (hq : P.q₀ = q) {k : ℕ}
    (cl : ((P.d^k:ℕ) : ZMod q) = 1) : Even k := by
  obtain ⟨two,one⟩ := square P hq
  rcases Nat.even_or_odd k with h|⟨i,rfl⟩
  · exact h
  rw [Nat.cast_pow,pow_succ,pow_mul,two,one_pow,one_mul] at cl
  exact (one cl).elim

theorem power (P : Parameters) {n : ℕ} (pp : IsPrimePow n) (hit : P.d ∣ n) :
    ∃ k > 0, n = P.d^k := by
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp pp
  have eq := (Nat.prime_dvd_prime_iff_eq P.d_prime hp).mp (P.d_prime.dvd_of_dvd_pow hit)
  exact ⟨k,hk,by rw [eq]⟩

theorem unramified (P : Parameters) (hq : P.q₀ = q) {n : ℕ}
    (pp : IsPrimePow n) (cl : (n:ZMod q) = 1) (early : n < P.d^2) : ¬ P.d ∣ n := by
  intro hit
  obtain ⟨k,h,rfl⟩ := power P pp hit
  obtain ⟨j,hj⟩ := even_power P hq cl
  exact early.not_ge (Nat.pow_le_pow_right P.d_prime.pos (by omega))

theorem isolated (P : Parameters) (hq : P.q₀ = q) (R : Parameters)
    (ne : R.d ≠ P.d) {n : ℕ} (hit : P.d ∣ n) : lambdaKResidueClass R.d q n = 0 := by
  by_cases pp : IsPrimePow n
  · by_cases cl : (n:ZMod q) = 1
    · obtain ⟨k,h,rfl⟩ := power P pp hit
      obtain ⟨j,hj⟩ := even_power P hq cl
      have non : ((P.d:ℕ) : ZMod R.d) ≠ 0 := fun z ↦
        ne ((Nat.prime_dvd_prime_iff_eq R.d_prime P.d_prime).mp
          ((ZMod.natCast_eq_zero_iff ..).mp z))
      have sign : chiK R.d P.d = 1 ∨ chiK R.d P.d = -1 := by
        rw [chiK_eq_legendreSym]
        exact legendreSym.eq_one_or_neg_one _ (by rwa [Int.cast_natCast])
      rw [lambdaKResidueClass,Nat.cast_pow,map_pow,hj,← two_mul,pow_mul]
      rcases sign with h|h <;> simp [h]
    · rw [lambdaKResidueClass_eq_ite,ite_eq_right cl]
  · simp [lambdaKResidueClass,ArithmeticFunction.vonMangoldt.residueClass,
      ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr pp]

theorem at_square (P : Parameters) (hq : P.q₀ = q) :
    lambdaKResidueClass P.d q (P.d^2) = log P.d := by
  have cl : ((P.d^2:ℕ) : ZMod q) = 1 := by rw [Nat.cast_pow,(square P hq).1]
  rw [lambdaKResidueClass]
  have r : ArithmeticFunction.vonMangoldt.residueClass (1:ZMod q) (P.d^2) = log P.d := by
    simp [ArithmeticFunction.vonMangoldt.residueClass,cl,
      ArithmeticFunction.vonMangoldt_apply_pow (by decide : 2 ≠ 0),
      ArithmeticFunction.vonMangoldt_apply_prime P.d_prime]
  rw [r,Nat.cast_pow,ZMod.natCast_self]
  simp [chiK]

end
end Twist27
