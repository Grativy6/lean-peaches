import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-! Bounds for the heat response and transfer of the strict gaps
from a comparison profile to nearby realizable profiles. -/
noncomputable section
namespace RingLab.Remote
open Set

/-- One moment of the spherical integral. x is 2v/(rs). -/
theorem moment {x : ℝ} (hx : 0 ≤ x) :
    let y := Real.sqrt (1-x)
    1-x ≤ y ∧ y ≤ 1 ∧ 1-1.5*x ≤ y^3 ∧ y^3 ≤ 1-1.5*x+x^2 := by
  dsimp only
  by_cases h : x ≤ 1
  · let y := Real.sqrt (1-x)
    have pos : 0 ≤ y := Real.sqrt_nonneg _
    have sq : y^2 = 1-x := Real.sq_sqrt (by linarith)
    have up : y ≤ 1 := by nlinarith
    have sub : 1-x ≤ y := by nlinarith
    refine ⟨sub,up,?_,?_⟩
    · have a := mul_nonneg (sq_nonneg (1-y)) (show 0 ≤ 2*y+1 by linarith)
      change 1-1.5*x ≤ y^3
      linarith only [a,sq]
    · have a : 2*y^3 ≤ (1-x)*(1+y^2) := by
        rw [← sq]
        nlinarith only [mul_nonneg (sq_nonneg y) (sq_nonneg (1-y))]
      rw [sq] at a
      change y^3 ≤ 1-1.5*x+x^2
      nlinarith only [a,sq_nonneg x]
  · rw [Real.sqrt_eq_zero_of_nonpos (by linarith : 1-x ≤ 0)]
    refine ⟨by linarith, by norm_num, by linarith, ?_⟩
    nlinarith only [sq_nonneg (x-0.75)]

/-- Center displacement can raise the inner maximum by only a quadratic
amount. The final small additive term covers the opposing remote tails. -/
theorem inner_lift {x u : ℝ}
    (h : u ≤ -0.15*x^2+1.5*0.00003001*|x|+1/10^18) :
    u < 0.0000000034 := by
  have sq := sq_nonneg (0.3*|x|-1.5*0.00003001)
  rw [sub_sq,mul_pow,sq_abs] at sq
  linarith

def fastest (v : ℝ → ℝ) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ x, 0 ≤ x → |v x| ≤ |v r|

/-- The comparison target need not itself be a finite sum. Uniform speed
error is required only at R and on the two competing regions. -/
theorem keep {v w : ℝ → ℝ} {r R a b gap : ℝ}
    (gapPos : 0 < gap) (radius : 0 ≤ R)
    (near : ∀ t, t ∈ Icc (1:ℝ) 3 → |w t| + gap ≤ |w R|)
    (far : ∀ t, b ≤ t → |w t| + gap ≤ |w R|)
    (diff : ∀ t, 0 ≤ t → |v t - w t| ≤ gap/3)
    (exclude : ∀ t, 0 ≤ t → (t ≤ 1 ∨ 3 ≤ t) → t ≤ a → |v t| < |v 2|)
    (top : fastest v r) : r ∈ Ioo a b := by
  have le : |w R| ≤ |w r|+2*(gap/3) := by
    have a1 := (abs_abs_sub_abs_le (v r) (w r)).trans (diff r top.1)
    have a2 := (abs_abs_sub_abs_le (v R) (w R)).trans (diff R radius)
    linarith only [(abs_le.mp a1).2,(abs_le.mp a2).1,top.2 R radius]
  have out : r ≤ 1 ∨ 3 ≤ r := by
    by_contra! bad
    linarith only [le,near r ⟨bad.1.le,bad.2.le⟩,gapPos]
  exact ⟨lt_of_not_ge (fun h => (exclude r top.1 out h).not_ge
    (top.2 2 (by norm_num))),lt_of_not_ge (fun h => by linarith only [far r h,le,gapPos])⟩

#print axioms moment
#print axioms inner_lift
#print axioms keep
end RingLab.Remote
