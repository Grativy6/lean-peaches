/-
Adapted for CLEAN PEACHES from the readable community RH proof at c8c3fcf76daf.
The flat chart is from Lib/General/Measure/QuadricDisintegration, the block matrix from
Lib/General/Groups/BesselGroups, and the translation argument from
Lib/SiegelWeil/OneVector/StandardQuadrics. The explicit integral row is Grativy6's
#11880 at ee0ce0a. The named displacement and pairing were contributed by
STARDUSTLC666 in #9503 and extracted in #12307. Apache-2.0; see LICENSES/.
-/
module

public import CleanPeaches.Row
public import Mathlib.Algebra.Star.SelfAdjoint
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The signed row in the hyperbolic chart

Only a star-stable ring of integers, an integral element of trace one and the integral
skew coefficient of the form enter the box comparison. At a community integral place
the skew coefficient is the inverse of its skew unit.
-/

@[expose] public section

namespace CleanPeaches.Quadric

open Matrix

variable {A σ ν : Type*} [CommRing A] [StarRing A]

/-- The arithmetic data used to translate this chart. -/
structure ChartData (A : Type*) [CommRing A] [StarRing A] where
  integers : Subring A
  star_mem : ∀ {z : A}, z ∈ integers → star z ∈ integers
  element : A
  element_mem : element ∈ integers
  element_add_star : element + star element = 1
  skewCoeff : skewAdjoint A
  skewCoeff_mem : skewCoeff.val ∈ integers

/-- Two outer blocks are paired by the identity. The middle block has matrix `T`. -/
def hyperbolicGram (σ : Type*) [DecidableEq σ] (T : Matrix ν ν A) :
    Matrix (σ ⊕ ν ⊕ σ) (σ ⊕ ν ⊕ σ) A :=
  fromBlocks 0 (fromCols 0 1) (fromRows 0 1) (T.fromBlocks 0 0 0)

/-- Evaluate the block matrix as the two paired terms and the remaining middle form. -/
theorem hyperbolic_value [Fintype σ] [DecidableEq σ] [Fintype ν]
    (T : Matrix ν ν A) (w : σ → A) (w' : ν ⊕ σ → A) :
    star (w ⊕ᵥ w') ⬝ᵥ hyperbolicGram σ T *ᵥ (w ⊕ᵥ w') =
      star w ⬝ᵥ (fun j ↦ w' (.inr j)) + star (fun j ↦ w' (.inr j)) ⬝ᵥ w +
      star (fun k ↦ w' (.inl k)) ⬝ᵥ T *ᵥ (fun k ↦ w' (.inl k)) := by
  simp [hyperbolicGram, dotProduct, mulVec, Fintype.sum_sum_type, Matrix.one_apply, mul_add,
    Finset.sum_add_distrib]
  ring

namespace ChartData

variable (D : ChartData A)

/-- The original flat-chart formula at the fibre coordinate `a`. -/
noncomputable def flatChart {ι : Type*} [Fintype ι] (T : Matrix ι ι A) (b : skewAdjoint A)
    (t : A) (w : ι → A) (a : skewAdjoint A) : Fin 2 ⊕ ι → A :=
  ![Ring.inverse (star t) * D.element * (D.skewCoeff.val * b.val - star w ⬝ᵥ T *ᵥ w) +
    t * a.val, t] ⊕ᵥ w

/-- The scaled coordinate box tests every coordinate against the same subring. -/
def box {ι : Type*} (u : A) : Set (ι → A) := {p | ∀ j, u * p j ∈ D.integers}

/-- Offsets whose quotient by `c ⋅ star c` is integral form an additive subgroup. -/
def allowedShifts (c : Aˣ) : AddSubgroup (skewAdjoint A) where
  carrier := {x | ((c * star c)⁻¹ : Aˣ).val * x.val ∈ D.integers}
  zero_mem' := by simp
  add_mem' := fun {x y} hx hy ↦ by
    change ((c * star c)⁻¹ : Aˣ).val * (x.val + y.val) ∈ D.integers
    rw [mul_add]
    exact D.integers.add_mem hx hy
  neg_mem' := fun {x} hx ↦ by
    change ((c * star c)⁻¹ : Aˣ).val * -x.val ∈ D.integers
    rw [mul_neg]
    exact D.integers.neg_mem hx

/-- The compensating displacement for the signed row `r`. It is fixed across the fibre. -/
def shift (c : Aˣ) (r : σ → A) (x : skewAdjoint A) : σ → A :=
  star (D.element * D.skewCoeff.val * x.val * c⁻¹.val) • star r

private theorem shift_pair [Fintype σ] (c : Aˣ) (r v : σ → A) (hrow : rowSum r v = c.val)
    (x : skewAdjoint A) :
    star (D.shift c r x) ⬝ᵥ v + star v ⬝ᵥ D.shift c r x = D.skewCoeff.val * x.val := by
  change r ⬝ᵥ v = c.val at hrow
  let y : A := D.element * D.skewCoeff.val * x.val * c⁻¹.val
  have hs : star (D.shift c r x) = y • r := by
    ext j
    simp [shift, y]
  have hy : y * c = D.element * D.skewCoeff.val * x.val := by
    simp [y, mul_assoc]
  have hc : star v ⬝ᵥ D.shift c r x = star (y * c) := by
    rw [shift, dotProduct_smul, star_dotProduct_star, hrow, smul_eq_mul]
    exact (star_mul' _ _).symm
  have hd : star D.skewCoeff.val = -D.skewCoeff.val := skewAdjoint.star_val_eq
  have hx : star x.val = -x.val := skewAdjoint.star_val_eq
  rw [hs, smul_dotProduct, hrow, smul_eq_mul, hc, hy, star_mul, star_mul, hd, hx]
  linear_combination (D.skewCoeff.val * x.val) * D.element_add_star

/-- On the shared paired coordinates, the row earns integrality of every scaled displacement. -/
theorem scaled_shift_mem [Fintype σ] {c : Aˣ} {r v : σ → A} {x : skewAdjoint A} {u : A}
    (hr : ∀ j, r j ∈ D.integers) (hrow : rowSum r v = c.val) (hx : x ∈ D.allowedShifts c)
    (hv : ∀ j, u * v j ∈ D.integers) (j : σ) : u * D.shift c r x j ∈ D.integers := by
  have hcu := row_implication D.integers.toSubsemiring hr hrow hv
  let ρ : A := ((c * star c)⁻¹ : Aˣ).val * x.val
  have hρ : ρ ∈ D.integers := hx
  have hx_eq : x.val = ((c * star c : Aˣ) : A) * ρ :=
    (Units.mul_inv_cancel_left (c * star c) x.val).symm
  have hy : D.element * D.skewCoeff.val * x.val * c⁻¹.val =
      D.element * D.skewCoeff.val * star c.val * ρ := by
    simp only [hx_eq, Units.val_mul, Units.coe_star]
    linear_combination (D.element * D.skewCoeff.val * star c.val * ρ) * c.mul_inv
  have he : u * D.shift c r x j = c.val * u *
      (star D.element * star D.skewCoeff.val * star ρ * star (r j)) := by
    simp only [shift, Pi.smul_apply, Pi.star_apply, smul_eq_mul, hy, star_mul, star_star]
    ring
  rw [he]
  exact D.integers.mul_mem hcu (D.integers.mul_mem (D.integers.mul_mem
    (D.integers.mul_mem (D.star_mem D.element_mem) (D.star_mem D.skewCoeff_mem))
    (D.star_mem hρ)) (D.star_mem (hr j)))

/-- Translating `b` by an allowed `x` and `w` by the row displacement preserves box membership
at the same fibre coordinate `a`. Only the forward row implication is used. -/
theorem flatChart_mem_box_iff [Fintype σ] [DecidableEq σ] [Fintype ν]
    (T : Matrix ν ν A) (b x : skewAdjoint A) (u t : A) (w : σ → A) (w' : ν ⊕ σ → A)
    (a : skewAdjoint A) {c : Aˣ} {r : σ → A} (hr : ∀ j, r j ∈ D.integers)
    (hrow : rowSum r (fun j ↦ w' (.inr j)) = c.val) (hx : x ∈ D.allowedShifts c) :
    D.flatChart (hyperbolicGram σ T) b t (w ⊕ᵥ w') a ∈ D.box u ↔
      D.flatChart (hyperbolicGram σ T) (b + x) t ((w + D.shift c r x) ⊕ᵥ w') a ∈ D.box u := by
  let e := D.shift c r x
  have hpair := D.shift_pair c r (fun j ↦ w' (.inr j)) hrow x
  have hvalue : D.skewCoeff.val * (b + x).val -
        star ((w + e) ⊕ᵥ w') ⬝ᵥ hyperbolicGram σ T *ᵥ ((w + e) ⊕ᵥ w') =
      D.skewCoeff.val * b.val - star (w ⊕ᵥ w') ⬝ᵥ hyperbolicGram σ T *ᵥ (w ⊕ᵥ w') := by
    rw [hyperbolic_value, hyperbolic_value, star_add, add_dotProduct, dotProduct_add,
      AddSubgroup.coe_add]
    linear_combination -hpair
  change D.flatChart _ b t _ a ∈ D.box u ↔
    D.flatChart (hyperbolicGram σ T) (b + x) t ((w + e) ⊕ᵥ w') a ∈ D.box u
  simp only [flatChart, hvalue]
  have parts (s : A) (z : σ → A) :
      (![s, t] ⊕ᵥ (z ⊕ᵥ w')) ∈ D.box u ↔
        (u * s ∈ D.integers ∧ u * t ∈ D.integers) ∧ (∀ j, u * z j ∈ D.integers) ∧
          ∀ k, u * w' k ∈ D.integers := by
    simp [box, Fin.forall_fin_two]
  rw [parts, parts]
  refine and_congr_right fun _ ↦ and_congr_left fun hw' ↦ ?_
  exact forall_congr' fun j ↦ by
    simp [e, mul_add, add_mem_cancel_right (D.scaled_shift_mem hr hrow hx (fun i ↦ hw' (.inr i)) j)]

end ChartData
end CleanPeaches.Quadric
