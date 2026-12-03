module

public import CleanPeaches.ShiftVolume
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic

/-! The original integer row in a split rational chart. The old, wrongly indexed and matched
slices have masses 1, 0 and 1 for the same two-atom fibre measure. -/

noncomputable section
open MeasureTheory Matrix CleanPeaches CleanPeaches.Quadric
open scoped ENNReal
open scoped Classical

namespace CleanPeaches.SignedFibreExample

-- Give the split algebra its own type so that its exchange involution is unambiguous.
def Split := ℚ × ℚ

local instance : CommRing Split := inferInstanceAs (CommRing (ℚ × ℚ))
local instance : MeasurableSpace Split := ⊤
local instance : MeasurableSingletonClass Split := ⟨fun _ ↦ trivial⟩

/-- Conjugation exchanges the two rational factors of the split algebra. -/
local instance : StarRing Split where
  star z := (show ℚ × ℚ from z).swap
  star_involutive _ := rfl
  star_add _ _ := rfl
  star_mul x y := Prod.ext (mul_comm x.2 y.2) (mul_comm x.1 y.1)

def integers : Subring Split := (Int.castRingHom ℚ).range.prod (Int.castRingHom ℚ).range

private lemma pair_mem (i j : ℤ) : ((i : ℚ), (j : ℚ)) ∈ integers :=
  ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩

def skew (s : ℚ) : skewAdjoint Split :=
  ⟨(s, -s), show (-s, s) = (-s, - -s) by simp⟩

def data : ChartData Split where
  integers := integers
  star_mem h := ⟨h.2, h.1⟩
  element := (1, 0)
  element_mem := pair_mem 1 0
  element_add_star := by
    apply Prod.ext
    · change (1 : ℚ) + 0 = 1
      norm_num
    · change (0 : ℚ) + 1 = 1
      norm_num
  skewCoeff := skew 1
  skewCoeff_mem := pair_mem 1 (-1)

def diagonalUnit (q : ℚ) (hq : q ≠ 0) : Splitˣ where
  val := (q, q)
  inv := (q⁻¹, q⁻¹)
  val_inv := Prod.ext (mul_inv_cancel₀ hq) (mul_inv_cancel₀ hq)
  inv_val := Prod.ext (inv_mul_cancel₀ hq) (inv_mul_cancel₀ hq)

def content := diagonalUnit 2 (by decide)
def scale := diagonalUnit 8 (by decide)
def row : Fin 2 → Split := ![2, -1]
def tail : Empty ⊕ Fin 2 → Split := Sum.elim Empty.elim ![6, 10]
def middle : Matrix Empty Empty Split := 0

private theorem integer_row (j : Fin 2) : row j ∈ data.integers := by
  fin_cases j
  · exact pair_mem 2 2
  · exact pair_mem (-1) (-1)

private theorem reads_two : rowSum row (fun j ↦ tail (.inr j)) = content.val := by
  rw [rowSum, Fin.sum_univ_two]
  apply Prod.ext <;> change (2 : ℚ) * 6 + -1 * 10 = 2 <;> norm_num

private theorem allowed : skew 4 ∈ data.allowedShifts content := by
  change ((content * star content)⁻¹ : Splitˣ).val * (skew 4).val ∈ integers
  have heq : ((content * star content)⁻¹ : Splitˣ).val * (skew 4).val = (1,-1) := by
    apply Prod.ext
    · change (2 : ℚ)⁻¹ * 2⁻¹ * 4 = 1
      norm_num
    · change (2 : ℚ)⁻¹ * 2⁻¹ * -4 = -1
      norm_num
  rw [heq]
  exact pair_mem 1 (-1)

theorem displacement : data.shift content row (skew 4) = ![(0, 4), (0, -2)] := by
  funext i
  fin_cases i
  · apply Prod.ext
    · change (0 : ℚ) * -1 * -4 * 2⁻¹ * 2 = 0
      norm_num
    · change (1 : ℚ) * 1 * 4 * 2⁻¹ * 2 = 4
      norm_num
  · apply Prod.ext
    · change (0 : ℚ) * -1 * -4 * 2⁻¹ * -1 = 0
      norm_num
    · change (1 : ℚ) * 1 * 4 * 2⁻¹ * -1 = -2
      norm_num

private theorem tail_mem (i : Empty ⊕ Fin 2) : tail i ∈ integers := by
  rcases i with i | i
  · exact i.elim
  · fin_cases i
    · exact pair_mem 6 6
    · exact pair_mem 10 10

private theorem first_only (s : Split) :
    (![s, scale.val] ⊕ᵥ ((0 : Fin 2 → Split) ⊕ᵥ tail)) ∈ data.box 1 ↔ s ∈ integers := by
  have ht : scale.val ∈ integers := pair_mem 8 8
  change (∀ i, 1 * (![s, scale.val] ⊕ᵥ ((0 : Fin 2 → Split) ⊕ᵥ tail)) i ∈ integers) ↔ _
  simp [Fin.forall_fin_two, ht, tail_mem]

private theorem zero_gram :
    star ((0 : Fin 2 → Split) ⊕ᵥ tail) ⬝ᵥ hyperbolicGram (Fin 2) middle *ᵥ
      ((0 : Fin 2 → Split) ⊕ᵥ tail) = 0 := by
  rw [hyperbolic_value]
  simp [middle]

private theorem half_not_int : (1 / 2 : ℚ) ∉ (Int.castRingHom ℚ).range := by
  rintro ⟨n, hn⟩
  change (n : ℚ) = 1 / 2 at hn
  have q : (n : ℚ) * 2 = 1 := by rw [hn]; norm_num
  have h : n * 2 = 1 := by exact_mod_cast q
  omega

private theorem zero_row_reading (s a : ℚ) :
    data.boxReading middle (skew s) 1 scale.val tail 0 (skew a) =
      if ((s / 8 + 8 * a, -8 * a) : Split) ∈ integers then 1 else 0 := by
  classical
  have h_inv : Ring.inverse scale.val = scale⁻¹.val := Ring.inverse_unit scale
  have first : scale⁻¹.val * data.element * (data.skewCoeff.val * (skew s).val) +
      scale.val * (skew a).val = ((s / 8 + 8 * a, -8 * a) : Split) := by
    apply Prod.ext
    · change (8 : ℚ)⁻¹ * 1 * (1 * s) + 8 * a = s / 8 + 8 * a
      ring
    · change (8 : ℚ)⁻¹ * 0 * (-1 * -s) + 8 * -a = -8 * a
      ring
  simp only [ChartData.boxReading, ChartData.flatChart, zero_gram, sub_zero,
    Set.indicator_apply, Pi.one_apply, first_only]
  change (if Ring.inverse scale.val * data.element * (data.skewCoeff.val * (skew s).val) +
      scale.val * (skew a).val ∈ integers then 1 else 0) = _
  rw [h_inv, first]
  split_ifs <;> first | rfl | contradiction

/-- The point at zero passes. Moving b alone turns its first coordinate into (1/2, 0). -/
theorem first_atom :
    data.boxReading middle (skew 0) 1 scale.val tail 0 (skew 0) = 1 ∧
    data.boxReading middle (skew 4) 1 scale.val tail 0 (skew 0) = 0 := by
  classical
  have h : ((1/2, 0) : Split) ∉ integers := fun h ↦ half_not_int h.1
  norm_num [zero_row_reading, h, show ((0,0) : Split) ∈ integers from pair_mem 0 0]

/-- The atom at 1/16 fails both unshifted-coordinate tests on the second rational component. -/
theorem second_atom :
    data.boxReading middle (skew 0) 1 scale.val tail 0 (skew (1/16)) = 0 ∧
    data.boxReading middle (skew 4) 1 scale.val tail 0 (skew (1/16)) = 0 := by
  classical
  have h (q : ℚ) : ((q, -(1/2)) : Split) ∉ integers := by
    intro hp
    apply half_not_int
    simpa using (Int.castRingHom ℚ).range.neg_mem (show -(1/2 : ℚ) ∈ _ from hp.2)
  norm_num [zero_row_reading, h]

def atoms : Measure (skewAdjoint Split) :=
  Measure.dirac (skew 0) + (2 : ℝ≥0∞) • Measure.dirac (skew (1/16))

/-- The matched slice has mass one by the public row theorem. Keeping w at zero gives mass zero. -/
theorem three_masses :
    data.fibreMass atoms middle (skew 0) 1 scale.val tail 0 = 1 ∧
    data.fibreMass atoms middle (skew 4) 1 scale.val tail 0 = 0 ∧
    data.fibreMass atoms middle (skew 4) 1 scale.val tail ![(0,4),(0,-2)] = 1 := by
  have h₀ : data.fibreMass atoms middle (skew 0) 1 scale.val tail 0 = 1 := by
    rw [ChartData.fibreMass, atoms, lintegral_add_measure, lintegral_smul_measure,
      lintegral_dirac, lintegral_dirac, first_atom.1, second_atom.1]
    simp
  have h₁ : data.fibreMass atoms middle (skew 4) 1 scale.val tail 0 = 0 := by
    rw [ChartData.fibreMass, atoms, lintegral_add_measure, lintegral_smul_measure,
      lintegral_dirac, lintegral_dirac, first_atom.2, second_atom.2]
    simp
  have hmatch := data.fibreMass_shift atoms middle (skew 0) (skew 4) 1 scale.val tail 0
    integer_row reads_two allowed
  have hz : skew 0 = 0 := by apply Subtype.ext; exact Prod.ext rfl (neg_zero)
  rw [hz, zero_add, zero_add, displacement] at hmatch
  exact ⟨h₀, h₁, hmatch.symm.trans (hz ▸ h₀)⟩


/-- In this original split-rational example, the allowed skew parameter is a multiple of four. -/
theorem in_family_iff (s : ℚ) :
    skew s ∈ data.allowedShifts content ↔ s / 4 ∈ (Int.castRingHom ℚ).range := by
  have h : ((content * star content)⁻¹ : Splitˣ).val * (skew s).val =
      ((s / 4, -(s / 4)) : Split) := by
    apply Prod.ext
    · change (2 : ℚ)⁻¹ * 2⁻¹ * s = s / 4
      ring
    · change (2 : ℚ)⁻¹ * 2⁻¹ * -s = -(s / 4)
      ring
  change _ * (skew s).val ∈ integers ↔ _
  rw [h]
  exact ⟨fun hs ↦ hs.1, fun hs ↦ ⟨hs, (Int.castRingHom ℚ).range.neg_mem hs⟩⟩

/-- The same family has mass w for w times the original two-atom measure. -/
theorem family_mass_variable (w : ℝ≥0∞) :
    (w • atoms) (data.allowedShifts content : Set (skewAdjoint Split)) = w := by
  let K : Set (skewAdjoint Split) := data.allowedShifts content
  have hK : MeasurableSet K := by
    change MeasurableSet (Subtype.val ⁻¹' {z : Split | ((content * star content)⁻¹ : Splitˣ).val * z ∈ integers})
    apply measurable_subtypeVal
    trivial
  have h0 : skew 0 ∈ K := (in_family_iff 0).2 (by simp)
  have hbad : skew (1/16) ∉ K := by
    intro h
    obtain ⟨n, hn⟩ := (in_family_iff _).1 h
    change (n : ℚ) = (1/16)/4 at hn
    have hq : (n : ℚ) * 64 = 1 := by rw [hn]; norm_num
    have hi : n * 64 = 1 := by exact_mod_cast hq
    omega
  change (w • atoms) K = w
  have hbad' : skew (16 : ℚ)⁻¹ ∉ K := by simpa only [one_div] using hbad
  simp [atoms, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hK, h0, hbad']

end CleanPeaches.SignedFibreExample

#print axioms CleanPeaches.SignedFibreExample.three_masses

#print axioms CleanPeaches.SignedFibreExample.family_mass_variable
