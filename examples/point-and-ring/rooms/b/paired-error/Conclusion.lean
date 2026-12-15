import Paired
import Location

/-! Assemble the pressure and turn comparison with the existing compact
maximum lemma. All radii below are ordinary radii. Every speed is divided
by the reference peak. The model-to-data hypotheses are derived in README. -/
noncomputable section
namespace RingLab.Paired
open scoped RealInnerProductSpace
open RingLab.Charge
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem paired_band {L : ℝ → E} {B X : E} {n : ℕ} {ref v : ℝ → ℝ}
    (count : n ≤ 1504) (price : ‖X‖^2 ≤ 0.000030)
    (turn : ⟪B,X⟫ ≤ 0.000015) (unit : ‖B‖^2 = 1)
    (two : ‖L 2‖^2 ≤ 21.747*0.17) (hit : ⟪L 2,B⟫ = 1)
    (other : ∀ r, 0 ≤ r → r ≤ 12 → ‖L r‖^2 ≤ 21.747*36)
    (overlap : ∀ r, 0 ≤ r → 0 ≤ ⟪L 2,L r⟫)
    (peak : ref 2 = 1)
    (outer : ∀ r, 0 ≤ r → Outside r → 0 ≤ ref r ∧ ref r ≤ 0.803)
    (faded : ∀ r, 12 ≤ r → |ref r| ≤ 0.000001)
    (profile : ∀ r, 12 ≤ r → ⟪L r,X⟫^2 ≤ 21.747*(n+1:ℝ)*0.000030)
    (speed : ∀ r, 0 ≤ r → v r = ref r - ⟪L r,X⟫)
    (cont : ContinuousOn v (Set.Icc 1 3)) : Located v := by
  apply band cont
  intro r hr out
  rw [speed r hr, speed 2 (by norm_num), peak]
  apply lt_of_lt_of_le _ (le_abs_self _)
  rcases le_total r 12 with h|h
  · obtain ⟨sign,hi⟩ := outer r hr out
    exact close price two (other r hr h) (overlap r hr) sign hi
  · exact distant count (profile r h) (faded r h) (center price two unit hit turn)

/-- Translation of the two nonnegative ppm limits into the joint bound. -/
theorem ppm {p d : ℝ} (hp : 0 ≤ p) (bill : p + 2*d ≤ 30)
    {L B X : E} (residual : ‖X‖^2 ≤ (p+2*d)/1000000)
    (turn : ⟪B,X⟫ ≤ d/1000000)
    (kernel : ‖L‖^2 ≤ 21.747*0.17) (unit : ‖B‖^2 = 1) (hit : ⟪L,B⟫ = 1) :
    0.99095 < 1 - ⟪L,X⟫ := by
  exact center (by linarith only [residual,bill]) kernel unit hit
    (by linarith only [hp,turn,bill])

#print axioms paired_band
#print axioms ppm
end RingLab.Paired
