/-
The fibre reading and its translated integrals follow the use of #11880 in
Lib/SiegelWeil/OneVector/StandardQuadrics.lean, m279 at c8c3fcf76daf, lines 218–251.
The signed row and chart are local to CLEAN PEACHES. See LICENSES/.
-/
module

public import CleanPeaches.QuadricShift
public import Mathlib.MeasureTheory.Group.LIntegral

/-!
# What the first fibre integral reads

For fixed chart data and tail coordinates, the same fibre coordinate receives the same
box reading at matched slices. An arbitrary inner measure can sum that equality. Translation
invariance of the outer measure then removes the compensating displacement.
-/

@[expose] public section
noncomputable section

namespace CleanPeaches.Quadric.ChartData

open Matrix MeasureTheory
open scoped ENNReal

variable {A σ ν : Type*} [CommRing A] [StarRing A] [Fintype σ] [DecidableEq σ] [Fintype ν]
variable (D : ChartData A)

/-- The 0-or-1 reading of the scaled coordinate box in the hyperbolic flat chart. -/
def boxReading (T : Matrix ν ν A) (b : skewAdjoint A) (u t : A) (w' : ν ⊕ σ → A)
    (w : σ → A) (a : skewAdjoint A) : ℝ≥0∞ :=
  (D.box u).indicator 1 (D.flatChart (hyperbolicGram σ T) b t (w ⊕ᵥ w') a)

/-- At the same `a`, matched slices give the same bit even when both points are outside. -/
theorem boxReading_shift (T : Matrix ν ν A) (b x : skewAdjoint A) (u t : A)
    (w' : ν ⊕ σ → A) (w : σ → A) (a : skewAdjoint A) {c : Aˣ} {r : σ → A}
    (hr : ∀ j, r j ∈ D.integers) (hrow : rowSum r (fun j ↦ w' (.inr j)) = c.val)
    (hx : x ∈ D.allowedShifts c) :
    D.boxReading T b u t w' w a =
      D.boxReading T (b + x) u t w' (w + D.shift c r x) a := by
  classical
  simp only [boxReading, Set.indicator_apply]
  exact if_congr (D.flatChart_mem_box_iff T b x u t w w' a hr hrow hx) rfl rfl

variable [MeasurableSpace (skewAdjoint A)]

/-- The box mass in one slice at fixed outer coordinate `w`. -/
def fibreMass (μ : Measure (skewAdjoint A)) (T : Matrix ν ν A) (b : skewAdjoint A)
    (u t : A) (w' : ν ⊕ σ → A) (w : σ → A) : ℝ≥0∞ :=
  ∫⁻ a, D.boxReading T b u t w' w a ∂μ

/-- The first fibre integral can reuse its value at the matching outer coordinate. -/
theorem fibreMass_shift (μ : Measure (skewAdjoint A)) (T : Matrix ν ν A)
    (b x : skewAdjoint A) (u t : A) (w' : ν ⊕ σ → A) (w : σ → A) {c : Aˣ} {r : σ → A}
    (hr : ∀ j, r j ∈ D.integers) (hrow : rowSum r (fun j ↦ w' (.inr j)) = c.val)
    (hx : x ∈ D.allowedShifts c) :
    D.fibreMass μ T b u t w' w =
      D.fibreMass μ T (b + x) u t w' (w + D.shift c r x) :=
  lintegral_congr fun a ↦ D.boxReading_shift T b x u t w' w a hr hrow hx

variable [MeasurableSpace (σ → A)]

/-- Integrate the fibre masses over the outer coordinate with measure `η`. -/
def totalMass (μ : Measure (skewAdjoint A)) (η : Measure (σ → A)) (T : Matrix ν ν A)
    (b : skewAdjoint A) (u t : A) (w' : ν ⊕ σ → A) : ℝ≥0∞ :=
  ∫⁻ w, D.fibreMass μ T b u t w' w ∂η

/-- The total is constant on `b + allowedShifts c` for a right-translation-invariant outer
measure. The displacement is independent of both integration variables. -/
theorem totalMass_shift (μ : Measure (skewAdjoint A)) (η : Measure (σ → A))
    [MeasurableAdd (σ → A)] [η.IsAddRightInvariant] (T : Matrix ν ν A)
    (b x : skewAdjoint A) (u t : A) (w' : ν ⊕ σ → A) {c : Aˣ} {r : σ → A}
    (hr : ∀ j, r j ∈ D.integers) (hrow : rowSum r (fun j ↦ w' (.inr j)) = c.val)
    (hx : x ∈ D.allowedShifts c) :
    D.totalMass μ η T b u t w' = D.totalMass μ η T (b + x) u t w' := by
  calc D.totalMass μ η T b u t w'
      = ∫⁻ w, D.fibreMass μ T (b + x) u t w' (w + D.shift c r x) ∂η :=
        lintegral_congr fun w ↦ D.fibreMass_shift μ T b x u t w' w hr hrow hx
    _ = D.totalMass μ η T (b + x) u t w' :=
      lintegral_add_right_eq_self (D.fibreMass μ T (b + x) u t w') (D.shift c r x)

end CleanPeaches.Quadric.ChartData
