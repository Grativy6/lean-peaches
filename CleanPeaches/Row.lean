/-
The integral-row calculation comes from Grativy6's community PR #11880, commit
ee0ce0a0e089397c9750dd8b21d317af2343c289. The forward lemma and reciprocal argument
are adapted from `research/scale-and-block-parity/IntegralRow.lean` at
4bdf57c5755819a732ccdec69f65e69bf9a06bc3 (Apache-2.0).
-/
module

public import CleanPeaches.Ledger
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

/-!
# The integral row

A row over `O` sends integral scaled coordinates to an integral scaled output.
When the output is a unit of the ambient ring, its reciprocal tests the return
implication for every multiplier. The prime swap at the end keeps the two rows fixed.
-/

@[expose] public section

namespace CleanPeaches

open Matrix

variable {A ι : Type*} [CommSemiring A]

/-- Multiplying each coordinate by `u` multiplies the value of the same finite row by `u`. -/
theorem mul_rowSum [Fintype ι] (u : A) (r v : ι → A) :
    u * rowSum r v = rowSum r (fun i ↦ u * v i) := by
  simpa only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul] using
    map_rowSum (u • (LinearMap.id : A →ₗ[A] A)) r v

/-- If the integral row `r` reads `c` from `v`, it sends integral scaled coordinates
`u * v i` to the integral reading `c * u`. -/
theorem row_implication [Fintype ι] (O : Subsemiring A) {r v : ι → A} {c u : A}
    (hr : ∀ i, r i ∈ O) (hrow : rowSum r v = c) (hv : ∀ i, u * v i ∈ O) : c * u ∈ O := by
  rw [mul_comm c u, ← hrow, mul_rowSum, rowSum]
  exact O.sum_mem fun i _ ↦ O.mul_mem (hr i) (hv i)

/-- For an ambient unit `c`, the return implication holds at every multiplier precisely
when scaling the coordinates by `c⁻¹` puts them in `O`. -/
theorem return_iff (O : Subsemiring A) (c : Aˣ) (v : ι → A) :
    (∀ u : A, c.val * u ∈ O → ∀ i, u * v i ∈ O) ↔ ∀ i, c⁻¹.val * v i ∈ O := by
  constructor
  · exact fun h ↦ h c⁻¹.val (by simp)
  · intro hdiv u hu i
    have h := O.mul_mem hu (hdiv i)
    rwa [mul_mul_mul_comm, c.mul_inv, one_mul] at h

/-- With the row in hand, its multiplier equivalence is decided at the single
multiplier `c⁻¹`. The row supplies the forward implication for every `u`. -/
theorem all_multipliers_iff [Fintype ι] (O : Subsemiring A) {r v : ι → A} (c : Aˣ)
    (hr : ∀ i, r i ∈ O) (hrow : rowSum r v = c.val) :
    (∀ u : A, (∀ i, u * v i ∈ O) ↔ c.val * u ∈ O) ↔ ∀ i, c⁻¹.val * v i ∈ O := by
  constructor
  · intro h
    exact (return_iff O c v).1 fun u ↦ (h u).2
  · intro hdiv u
    exact ⟨row_implication O hr hrow, (return_iff O c v).2 hdiv u⟩

namespace PrimeSwap

/-- Replace `2 * 5` by `2 * 7` in the second coordinate. The two old readings agree.
The signed rows give different readings after the edit. -/
theorem row_readings :
    (![2, -1] ⬝ᵥ ![6, 10] : ℤ) = 2 ∧ (![-3, 2] ⬝ᵥ ![6, 10] : ℤ) = 2 ∧
    (![2, -1] ⬝ᵥ ![6, 14] : ℤ) = -2 ∧ (![-3, 2] ⬝ᵥ ![6, 14] : ℤ) = 10 := by
  decide

/-- At the reciprocal of the first edited reading both coordinates are integers. -/
theorem first_row_quotients :
    ((-2 : ℚ)⁻¹ * 6 = -3) ∧ ((-2 : ℚ)⁻¹ * 14 = -7) := by
  norm_num

/-- At `u = 1/10` the second edited row reads an integer but a scaled coordinate
has reduced denominator five. -/
theorem second_row_fails_return :
    let O := (Int.castRingHom ℚ).range
    let v : Fin 2 → ℚ := ![6, 14]
    let r : Fin 2 → ℚ := ![-3, 2]
    let u : ℚ := 1 / 10
    (r ⬝ᵥ v) * u ∈ O ∧ ¬ ∀ i, u * v i ∈ O := by
  dsimp only
  constructor
  · refine ⟨1, ?_⟩
    norm_num [dotProduct, Fin.sum_univ_two]
  · intro hv
    obtain ⟨z, hz⟩ := hv 0
    change (z : ℚ) = _ at hz
    have hq : (z : ℚ) * 5 = 3 := by
      rw [hz]
      norm_num
    have hi : z * 5 = 3 := by exact_mod_cast hq
    omega

end PrimeSwap
end CleanPeaches
