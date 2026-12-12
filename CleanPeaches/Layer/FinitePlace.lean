module

public import CleanPeaches.Translation.Permits
public import CleanPeaches.Row
public import Lib.SiegelWeil.OneVector.FinitePlaceDensity

/-! A separate consumer of the community finite-place argument around
#11880. Its source is unchanged. An integral row gives containment.
The return test is exactly what turns the volume bound into equality. -/

open New New.Floors SemilocalField MeasureTheory Matrix
open scoped ENNReal

@[expose] public section

namespace CleanPeaches.Layer.FinitePlace

variable {A ι : Type} [SemilocalField A] [StarRing A] [P : IntegralPlace A]
  [Fintype ι]

def allScales (v : ι → A) : Set A := {u | ∀ j, u * v j ∈ P.integers}
def rowScales (c : Aˣ) : Set A := {u | c.val * u ∈ P.integers}

variable {c : Aˣ} {v r : ι → A} {i : ι}

theorem row_only (hr : ∀ j, r j ∈ P.integers) (e : r ⬝ᵥ v = c.val) :
    allScales v ⊆ rowScales c := by
  intro u hu
  exact row_implication P.integers.toSubsemiring (r:=r) (v:=v) (c:=c.val)
    (u:=u) hr e hu

theorem return_test (hr : ∀ j, r j ∈ P.integers) (e : r ⬝ᵥ v = c.val) :
    allScales v = rowScales c ↔ ∀ j, c⁻¹.val * v j ∈ P.integers := by
  rw [Set.ext_iff]
  exact all_multipliers_iff P.integers.toSubsemiring (r:=r) (v:=v) c hr e

theorem volume_bound (hi : IsUnit (v i)) (hr : ∀ j, r j ∈ P.integers)
    (e : r ⬝ᵥ v = c.val) :
    P.contentIndex i v ≤ (P.modulus c)⁻¹ := by
  rw [IntegralPlace.contentIndex, iInf_pos hi, ←IntegralPlace.volume_setOf_mul_mem c]
  exact measure_mono (row_only hr e)

/-- A missing multiplier would lie in an open gap. Haar volume gives
a nonempty open gap positive mass, so equality forces the return. -/
theorem volume_eq_iff_return (hi : IsUnit (v i)) (hr : ∀ j, r j ∈ P.integers)
    (e : r ⬝ᵥ v = c.val) :
    P.contentIndex i v = (P.modulus c)⁻¹ ↔ ∀ j, c⁻¹.val * v j ∈ P.integers := by
  rw [←return_test hr e,IntegralPlace.contentIndex,iInf_pos hi,
    ←IntegralPlace.volume_setOf_mul_mem c]
  change volume (allScales v) = volume (rowScales c) ↔ _
  refine ⟨?_,fun same => congrArg volume same⟩
  intro same
  have small := row_only hr e
  have closed : IsClosed (allScales v) := by
    have eq : allScales v = ⋂ j, (fun u : A => u * v j) ⁻¹' (P.integers : Set A) := by
      ext u
      simp [allScales]
    rw [eq]
    exact isClosed_iInter fun j => isCompact_O.isClosed.preimage (by fun_prop)
  have opened : IsOpen (rowScales c) :=
    isOpen_O.preimage (show Continuous fun u : A => c.val * u by fun_prop)
  have finite : volume (allScales v) ≠ ∞ := by
    rw [same,rowScales,IntegralPlace.volume_setOf_mul_mem]
    simp
  have null : volume (rowScales c \ allScales v) = 0 := by
    rw [measure_sdiff small closed.measurableSet.nullMeasurableSet finite,same,tsub_self]
  refine Set.Subset.antisymm small ?_
  intro u hu
  by_contra missing
  exact ((opened.sdiff closed).measure_pos volume ⟨u,hu,missing⟩).ne' null

/-- Here the two-way premise is supplied by the actual public theorem
used in StandardQuadrics. Only the scalar-to-vector half is needed
to discharge the missing reciprocal test. -/
theorem community_supplies_return (hi : IsUnit (v i)) :
    ∃ c : Aˣ, ∃ r : ι → A, (∀ j, r j ∈ P.integers) ∧ r ⬝ᵥ v = c.val ∧
      (∀ j, c⁻¹.val * v j ∈ P.integers) ∧ P.contentIndex i v = (P.modulus c)⁻¹ := by
  classical
  obtain ⟨c,r,hr,eq,both⟩ := P.exists_content (p:=v) hi
  have back := (both c⁻¹.val).mpr (by simp)
  exact ⟨c,r,hr,eq,back,(volume_eq_iff_return hi hr eq).mpr back⟩

end CleanPeaches.Layer.FinitePlace
