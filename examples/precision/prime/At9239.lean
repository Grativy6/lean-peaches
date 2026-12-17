import Check27
import New.Reduction.Zeros.Criterion

/-! Instantiate the first-square test in a half-plane where all the
twists are unconditionally clear by the library theorem at one. -/
namespace Twist27.Demo
open New Real Quiet24
noncomputable section
def P : Parameters := ⟨18480,9239,dvd_refl _,by norm_num,by decide⟩

theorem box (H : ℝ) : Clear 18480 1 H P := fun _ _ h _ ↦ entireL_ne_zero _ h

theorem pair (H : ℝ) :
    ∃ R : Parameters, R.q₀ = 18480 ∧ 9239 < R.d ∧ Clear 18480 1 H P ∧ Clear 18480 1 H R ∧
      (∀ n < 85359121, lambdaKResidueClass R.d 18480 n = lambdaKResidueClass P.d 18480 n) ∧
      (∀ x : ℝ, 0 < x → x ≤ 85359121 → ramp R 18480 x = ramp P 18480 x) ∧
      gap R 18480 1 85359122 = gap P 18480 1 85359122 +
        log 9239 / (85359121 * 85359122) := by
  obtain ⟨R,h,big,good,keep⟩ := clone P (q:=18480) rfl (by norm_num : (1:ℝ)/2 < 1) H 9239
  have same : P.d < R.d := big
  have f : Fits P (P.d^2) R := ⟨h,same.le,keep⟩
  refine ⟨R,h,big,box H,good,keep,?_,?_⟩
  · intro x pos le
    have endpt : x ≤ ↑(P.d^2:ℕ) := by rw [show P.d^2=85359121 by decide]; exact_mod_cast le
    exact congrFun (unchanged f) ⟨x,pos,endpt⟩
  · have jumpValue : jump P = log 9239 / (85359121 * 85359122) := by
      unfold jump
      rw [show P.d=9239 from rfl]
      norm_num
    exact (step_once P R rfl same.ne' keep).trans (congrArg (fun z ↦ gap P 18480 1 85359122 + z) jumpValue)

end
end Twist27.Demo
