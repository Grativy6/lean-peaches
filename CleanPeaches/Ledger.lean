module

public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Algebra.BigOperators.Module

/-! A signed row carries its coefficients through a linear measurement. -/

@[expose] public section

namespace CleanPeaches

open scoped BigOperators

variable {ι R V W : Type*} [Fintype ι] [Semiring R]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]

/-- The value of a finite row with the coefficients that produced it. -/
def rowSum (r : ι → R) (v : ι → V) : V := ∑ i, r i • v i

/-- Measuring the row is the same as applying its saved coefficients to the measurements. -/
theorem map_rowSum (T : V →ₗ[R] W) (r : ι → R) (v : ι → V) :
    T (rowSum r v) = rowSum r (fun i ↦ T (v i)) := by
  simp [rowSum]

end CleanPeaches
