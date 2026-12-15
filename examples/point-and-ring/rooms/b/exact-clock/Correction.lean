import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic

/-! A local quadratic error after choosing directions dual to the readings.
All statements are conditional on the norm estimates in finite.md. -/
noncomputable section

namespace RingLab.History
open Set Metric
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]

/-- If the constant error is small and the remaining change is at most half
the movement, solve the nonlinear equalities together, exactly. -/
theorem correct {r : ℝ} (hr : 0 < r) (error : E → E)
    (small : ‖error 0‖ ≤ r/2)
    (deltaBound : ∀ x y : E, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖error x - error y‖ ≤ (1/2:ℝ)*‖x-y‖) :
    ∃ x, ‖x‖ ≤ r ∧ x + error x = 0 := by
  let f := fun x => -error x
  let s := closedBall (0:E) r
  have mem (x : E) : x ∈ s ↔ ‖x‖ ≤ r := by simp [s, mem_closedBall]
  have self : MapsTo f s s := by
    intro x hx
    have h := deltaBound x 0 ((mem x).mp hx) (by simpa using hr.le)
    rw [sub_zero] at h
    rw [mem]
    change ‖-error x‖ ≤ r
    rw [norm_neg]
    have m : ‖error x‖ ≤ ‖error x - error 0‖ + ‖error 0‖ := by
      simpa using norm_add_le (error x - error 0) (error 0)
    linarith only [m,h,small,(mem x).mp hx]
  have contract : ContractingWith (1/2 : ℝ≥0) (MapsTo.restrict f s s self) := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (-error x.val) (-error y.val) ≤ _ * dist x.val y.val
    rw [dist_eq_norm, dist_eq_norm, neg_sub_neg, norm_sub_rev]
    norm_num
    exact deltaBound x.val y.val ((mem _).mp x.property) ((mem _).mp y.property)
  have hs : IsComplete s := isClosed_closedBall.isComplete
  have hz : (0 : E) ∈ s := (mem _).mpr (by simpa using hr.le)
  obtain ⟨x,hx,fix,_⟩ := ContractingWith.exists_fixedPoint' hs self contract hz
    (edist_ne_top _ _)
  refine ⟨x,(mem _).mp hx,?_⟩
  change -error x = x at fix
  exact eq_neg_iff_add_eq_zero.mp fix.symm

/-- General estimates usable with an arbitrary number of channels. t is
the size of the distant addition and k bounds the fixed correction basis. -/
theorem exact_match {r t k : ℝ} (hr : 0 < r)
    (radius : t*(k+t) ≤ r/2) (lip : 2*k*(t+k*r) ≤ 1/2)
    (work : E → E) (base : E)
    (small : ‖work 0 - base‖ ≤ k*t + t^2)
    (quad : ∀ x y, ‖(work x - base - x) - (work y - base - y)‖ ≤
      k*((t+k*‖x‖)+(t+k*‖y‖))*‖x-y‖) :
    ∃ x, ‖x‖ ≤ r ∧ work x = base := by
  let error := fun x => work x - base - x
  have a : ‖error 0‖ ≤ r/2 := by
    dsimp [error]
    rw [sub_zero]
    linarith only [small,radius]
  have b : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖error x - error y‖ ≤ (1/2:ℝ)*‖x-y‖ := by
    intro x y hx hy
    refine (quad x y).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have h := mul_le_mul_of_nonneg_left (add_le_add hx hy) (sq_nonneg k)
    linarith only [h,lip]
  obtain ⟨x,hx,e⟩ := correct hr error a b
  refine ⟨x,hx,sub_eq_zero.mp ?_⟩
  dsimp [error] at e
  rwa [add_comm,sub_add_cancel] at e

#print axioms correct
#print axioms exact_match
end RingLab.History
