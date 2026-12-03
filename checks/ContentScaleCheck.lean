module

import CleanPeaches.ContentScale

open MeasureTheory CleanPeaches.Quadric
open scoped ENNReal

variable {A : Type*} [CommRing A] [StarRing A] [MeasurableSpace A] [MeasurableMul A]
variable (D : ChartData A) (ambient : Measure A) [SigmaFinite ambient]
variable (u : Aˣ) (d : ℝ≥0∞) (h₀ : d ≠ 0) (hfin : d ≠ ∞)
  (hmap : ambient.map (u.val * ·) = d • ambient) (hO : MeasurableSet (D.integers : Set A))

/-- With one coordinate, the content cancels the entire box-scaling factor. -/
example :
    (∫⁻ x in D.box u.val, D.contentIndex ambient (0 : Fin 1) x ∂Measure.pi (fun _ : Fin 1 ↦ ambient)) =
      ∫⁻ x in D.box 1, D.contentIndex ambient (0 : Fin 1) x ∂Measure.pi (fun _ : Fin 1 ↦ ambient) := by
  simpa using D.content_box_scale ambient u d h₀ hfin hmap (id : Fin 1 → Fin 1) 0 hO

/-- Three coordinates, with two of them read for content, leave exactly two powers. -/
example (select : Fin 2 → Fin 3) :
    (∫⁻ x in D.box u.val, D.contentIndex ambient (0 : Fin 2) (fun j ↦ x (select j))
      ∂Measure.pi (fun _ : Fin 3 ↦ ambient)) =
      d ^ 2 * ∫⁻ x in D.box 1, D.contentIndex ambient (0 : Fin 2) (fun j ↦ x (select j))
        ∂Measure.pi (fun _ : Fin 3 ↦ ambient) := by
  simpa using D.content_box_scale ambient u d h₀ hfin hmap select 0 hO

/-- At a specified nonunit the empty infimum reads as infinity, before and after a unit scaling. -/
example {v : Fin 2 → A} (hv : ¬ IsUnit (v 0)) :
    D.contentIndex ambient 0 v = ∞ ∧
      D.contentIndex ambient 0 (fun j ↦ u.val * v j) = ∞ := by
  rw [D.contentIndex_scale ambient u d h₀ hmap 0 v hO]
  simp [ChartData.contentIndex, hv, h₀]

#print axioms CleanPeaches.Quadric.ChartData.contentIndex_scale
#print axioms CleanPeaches.Quadric.ChartData.content_box_scale
