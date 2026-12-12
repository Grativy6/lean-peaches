module

public import CleanPeaches.Layer.RowLayer

/-! A strict inequality witnessed by two units. -/

open New New.Floors SemilocalField MeasureTheory Matrix
open scoped ENNReal

@[expose] public section

namespace CleanPeaches.Layer

open CorpusReceipt

namespace FinitePlace

variable {A : Type} [SemilocalField A] [StarRing A] [P : IntegralPlace A]

/-- In any such place with an integral ambient unit whose inverse is
outside O, even a signed integral row with unit output can overestimate
the volume. Both inputs used to distinguish the answers are units. -/
theorem strict_example (c : Aˣ) (mem : c.val ∈ P.integers)
    (outside : c⁻¹.val ∉ P.integers) :
    let v : Fin 2 → A := ![1,1]
    let r : Fin 2 → A := ![1+c.val,-1]
    (∀ j, r j ∈ P.integers) ∧ r ⬝ᵥ v = c.val ∧
      read c 1 ∧ read c c⁻¹ ∧ ask v 1 ∧ ¬ask v c⁻¹ ∧
      OpenAt (read c) silent (ask v) 1 ∧ ¬Decodes (read c) (ask v) silent ∧
      P.contentIndex 0 v < (P.modulus c)⁻¹ := by
  intro v r
  have hr : ∀ j, r j ∈ P.integers := by
    intro j
    fin_cases j
    · exact add_mem (one_mem _) mem
    · exact neg_mem (one_mem _)
  have e : r ⬝ᵥ v = c.val := by simp [r,v,dotProduct,Fin.sum_univ_two]
  have hi : IsUnit (v 0) := isUnit_one
  have yes : read c 1 := by
    change c.val * (1 : Aˣ).val ∈ P.integers
    simpa using mem
  have ok : ask v 1 := by
    intro j
    fin_cases j <;> simp [v]
  have bad : ¬ask v c⁻¹ := by
    intro all
    have h : c⁻¹.val * 1 ∈ P.integers := all 0
    exact outside (by simpa using h)
  exact ⟨hr,e,yes,yes_layer c,ok,bad,open_if_missing hi hr e bad yes,
    fun h => bad ((exact_iff_return hi hr e).mp h),
    lt_of_le_of_ne (volume_bound hi hr e) (fun h => bad ((volume_eq_iff_return hi hr e).mp h))⟩

end FinitePlace

end CleanPeaches.Layer
