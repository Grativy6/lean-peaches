import Quiet
import Lib.Analytic.QuadraticTwist
import TauCeti.NumberTheory.LSeries.PrimesInAP

/-! Refine the progression while retaining the original character group.
Adapted from Lib/Analytic/QuadraticTwist.lean, m947 and m279,
Copyright 2026 Anthropic, PBC. Apache-2.0. -/
namespace Twist27
open New DirichletCharacter Nat Real ZMod
noncomputable section
variable {q : ℕ} [NeZero q] {β H : ℝ}

/-- This is precisely the simultaneous nonvanishing in the criterion. -/
def Clear (q : ℕ) [NeZero q] (β H : ℝ) (P : Parameters) : Prop :=
  ∀ (ξ : DirichletCharacter ℂ q) (s : ℂ),
    β ≤ s.re → |s.im| ≤ H → entireL (ξ.legendreTwist P.d) s ≠ 0

theorem seven (P : Parameters) : P.d % 8 = 7 := by
  have h := (show 16 ∣ 18480 by decide).trans (P.dvd_q₀.trans P.q₀_dvd_and_not_dvd.1)
  omega

theorem classData (P : Parameters) (eq : P.q₀ = q) :
    18480 ∣ q ∧ P.d ≡ q/2-1 [MOD q] ∧ P.d.Coprime q := by
  subst q
  have even := (show 2 ∣ 18480 by decide).trans P.dvd_q₀
  exact ⟨P.dvd_q₀,(Nat.modEq_div_two_sub_one_iff (even_iff_two_dvd.mpr even)
    (NeZero.ne _)).mpr P.q₀_dvd_and_not_dvd,(P.coprime_q₁_d 0).coprime_mul_right.symm⟩

/-- Only the progression in the infinitude step is refined. The zero
count still ranges over the original twists modulo q. -/
theorem refine_class (P : Parameters) (eq : P.q₀ = q)
    (above : 1/2 < β) (H : ℝ) {M : ℕ} (inc : q ∣ M) (unit : P.d.Coprime M) (X : ℕ) :
    ∃ R : Parameters, R.q₀ = q ∧ X < R.d ∧ R.d ≡ P.d [MOD M] ∧ Clear q β H R := by
  classical
  have pos := NeZero.pos q
  have nz : NeZero M := ⟨fun h ↦ by
    rw [h,Nat.coprime_zero_right] at unit
    have := P.sixty_four_lt_d
    omega⟩
  obtain ⟨mulQ,old,cop⟩ := classData P eq
  have eight := (show 8 ∣ 18480 by decide).trans mulQ
  have good (d : ℕ) (_ : d.Prime) (hd : (d:ZMod q) = P.d) : d%8 = 7 ∧ q.Coprime d := by
    have e := (ZMod.natCast_eq_natCast_iff ..).mp hd
    exact ⟨Eq.trans (e.of_dvd eight) (seven P),Coprime.symm (e.gcd_eq.trans cop)⟩
  obtain ⟨δ,rfl⟩ : ∃ δ, β = 1/2 + 9*δ := ⟨(β-1/2)/9,by ring⟩
  have posδ : 0 < δ := by linarith
  have count := zero_density_legendreTwist posδ H good
  have many := Nat.infinite_setOf_prime_and_eq_mod_and_notMem_of_ncard_isBigO
    ((ZMod.isUnit_iff_coprime P.d M).mpr unit)
    (S:={d | IsBadPrime (P.d:ZMod q) (1/2+9*δ) H d}) (B:=1-δ) (by linarith) count
  obtain ⟨d,⟨pr,cl,avoid⟩,far⟩ := Set.infinite_iff_exists_gt.mp many X
  have hM := (ZMod.natCast_eq_natCast_iff ..).mp cl
  have hq := hM.of_dvd inc
  have same := (ZMod.natCast_eq_natCast_iff ..).mpr hq
  obtain ⟨mod8,co⟩ := good d pr same
  have even := (show 2 ∣ 8 by decide).trans eight
  have pair := (Nat.modEq_div_two_sub_one_iff (even_iff_two_dvd.mpr even) pos.ne').mp (hq.trans old)
  let R : Parameters := ⟨q,d,mulQ,pr,pair⟩
  refine ⟨R,rfl,far,hM,?_⟩
  intro ξ s re im zero
  have : Fact d.Prime := ⟨pr⟩
  change entireL (ξ.legendreTwist d) s = 0 at zero
  rw [entireL,ite_eq_right (legendreTwist_ne_one ξ d (by omega) co)] at zero
  exact avoid ⟨same,ξ,⟨s,re,im,zero⟩⟩

end
end Twist27
