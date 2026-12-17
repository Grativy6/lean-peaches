import Limits

/-! Make the nonuniformity visible along any proposed observation
schedule, with each state certified on a growing box. -/
namespace Twist27
open New Real Filter Topology Finset
noncomputable section
variable {q : ℕ} [NeZero q]

theorem program (hq : 18480 ∣ q) (v : ℕ → ℝ) (cut : ℕ → ℕ) :
    ∃ d : ℕ → Parameters, Series q d ∧ ∀ n, cut n < (d n).d ∧
      step q (d n) (v n) = 1/q.totient := by
  obtain ⟨d,s,f⟩ := build hq cut (fun n ↦ ⌈exp (v n+1)⌉₊)
  refine ⟨d,s,?_⟩
  intro n
  exact ⟨(f n).1,silent_step _ (f n).2 (Nat.le_ceil _)⟩

/-- Hold one ordinary box fixed, then request any lower bound on the
prime and any fixed time. The discrepancy can occur that far out. -/
theorem any_time (hq : 18480 ∣ q) {β : ℝ} (above : 1/2 < β) (H v : ℝ) (X : ℕ) :
    ∃ P : Parameters, P.q₀ = q ∧ X < P.d ∧ Clear q β H P ∧
      step q P v = 1/q.totient ∧ Tendsto (step q P) atTop (𝓝 0) := by
  obtain ⟨d,s,f⟩ := program hq (fun _ ↦ v) (fun _ ↦ X)
  obtain ⟨n,box⟩ := (s.box above H).exists
  exact ⟨d n,s.modulus n,(f n).1,box,(f n).2,time_first _ (s.modulus n)⟩

end
end Twist27
