import clients.AverageCertificate
import clients.GroupWitness

/-! Critical line through height 53. The finite count, 70-term base
and 55-term correction are identical to those used at height 50. -/
namespace CleanPeaches.HeightFiftyThree
open PairedLists GroupWitness HeightClient PeriodTail

def boundQ := chargeQ base extra data.base.den 10 1000000000000 24576 1565364110 1024

theorem paid : ((53:ℚ)^2+4)*boundQ < 229/50 := by decide +kernel

theorem next_fails : 229/50 < ((54:ℚ)^2+4)*boundQ := by decide +kernel

theorem result : UpTo 53 := by
  obtain ⟨z,h⟩ := PeriodTail.bound normalized base_pass extra_pass
    (by decide : 0 < 10) (by decide : 0 < 1000000000000)
    (by decide : 10^2 ≤ 24576) counted.le
  have cap : ∀ n ≥ 24576, SecondRow.total z.P z.Q 10 n ≤ (boundQ:ℝ) := by
    simpa only [Nat.cast_ofNat,boundQ] using h
  apply PeriodTail.certify z (by norm_num : (1:ℝ) ≤ 10) (by norm_num) cap
  · unfold boundQ chargeQ mean
    positivity
  · have p := (Rat.cast_lt (K:=ℝ)).mpr paid
    push_cast at p
    exact p.trans_le lower

theorem through_53 (s : ℂ) (zero : riemannZeta s = 0)
    (nontrivial : ¬∃ n : ℕ, s = -2*((n:ℂ)+1)) (height : |s.im| ≤ 53) :
    s.re = 1/2 :=
  result s zero nontrivial (by rintro rfl; exact riemannZeta_one_ne_zero zero) height

end CleanPeaches.HeightFiftyThree
