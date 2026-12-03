/-
The unit-box argument specializes the ideal cover from the community RH proof at m279,
Lib/SiegelWeil/OneVector/FinitePlaceDensity.lean 248–298 and Lib/SiegelWeil/Mass.lean
244–266. The ideal series is the one in Lib/Adelic/Adeles/LocalFactors.lean 540–544.
Compare Tau Ceti's Module.submoduleZeta_antitone at 1fb0789b. Apache-2.0; see LICENSES/.
-/
module

public import CleanPeaches.ContentScale
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Tactic

/-! # How the ideal index pays for the unit box -/

@[expose] public section
noncomputable section

open MeasureTheory Measure Set
open scoped ENNReal

namespace CleanPeaches

/-- The ideal sum at a natural exponent. An infinite quotient has cardinal convention zero
and does not enter this sum. -/
def idealSeries (O : Type*) [CommRing O] (s : ℕ) : ℝ≥0∞ :=
  ∑' I : {I : Ideal O // I.cardQuot ≠ 0}, (I.val.cardQuot : ℝ≥0∞)⁻¹ ^ s

theorem idealSeries_antitone (O : Type*) [CommRing O] : Antitone (idealSeries O) := by
  intro s k h
  apply tsum_le_tsum
  intro I
  have hN : 1 ≤ (I.val.cardQuot : ℝ≥0∞) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr I.property
  exact pow_le_pow_of_le_one zero_le (ENNReal.inv_le_one.mpr hN) h

namespace Quadric.ChartData

variable {A K J X : Type*} [CommRing A] [StarRing A] (D : ChartData A)
variable [Fintype K] [Fintype J] [Fintype X] [MeasurableSpace A] [MeasurableMul A]

/-- The signed row, the unit it reads, and the column that supports the return direction. -/
def HasSignedContent (v : J → A) : Prop :=
  ∃ c : Aˣ, ∃ r : J → A, (∀ j, r j ∈ D.integers) ∧ rowSum r v = c.val ∧
    ∀ j, c⁻¹.val * v j ∈ D.integers

/-- An integral ambient unit generates a finite-index ideal whose index is its inverse modulus. -/
def HasPrincipalIndices (m : A →* ℝ≥0∞) : Prop :=
  ∀ c : Aˣ, c.val ∈ D.integers → ∃ I : Ideal D.integers, I.cardQuot ≠ 0 ∧
    D.integers.subtype '' (I : Set D.integers) = {a : A | c⁻¹.val * a ∈ D.integers} ∧
      (I.cardQuot : ℝ≥0∞) = (m c.val)⁻¹

/-- A box which uses O on the free coordinates and one common ideal on the selected ones. -/
def idealBox (axes : K ⊕ J ≃ X) (I : Ideal D.integers) : Set (X → A) :=
  Set.univ.pi fun k ↦ Sum.elim (fun _ : K ↦ (D.integers : Set A))
    (fun _ : J ↦ D.integers.subtype '' (I : Set D.integers)) (axes.symm k)

omit [MeasurableMul A] in
/-- At unit ambient normalization each independently selected entry contributes a copy
of the ideal volume. -/
theorem idealBox_volume (ambient : Measure A) [SigmaFinite ambient] (axes : K ⊕ J ≃ X)
    (I : Ideal D.integers) (hA : ambient (D.integers : Set A) = 1) :
    (Measure.pi (fun _ : X ↦ ambient)) (D.idealBox axes I) =
      ambient (D.integers.subtype '' (I : Set D.integers)) ^ Fintype.card J := by
  classical
  simp [idealBox, Measure.pi_pi, ← axes.prod_comp, Fintype.prod_sum_type, hA]

/-- Summing one unit-box content reading costs at most the ideal series at the number of
selected coordinates minus one. The finite estimate for that series is a separate input. -/
theorem unitBox_content_le (ambient : Measure A) [SigmaFinite ambient] (axes : K ⊕ J ≃ X) (i : J)
    (m : A →* ℝ≥0∞) (hmap : ∀ c : Aˣ, ambient.map (c.val * ·) = (m c.val)⁻¹ • ambient)
    (hO : MeasurableSet (D.integers : Set A)) (hA : ambient (D.integers : Set A) = 1)
    (hregular : ∀ᵐ x : X → A ∂Measure.pi (fun _ : X ↦ ambient),
      x ∈ D.box 1 → IsUnit (x (axes (.inr i))))
    (hrows : ∀ v : J → A, (∀ j, v j ∈ D.integers) → IsUnit (v i) → D.HasSignedContent v)
    (hideal : D.HasPrincipalIndices m) :
    (∫⁻ x in D.box 1, D.contentIndex ambient i (fun j ↦ x (axes (.inr j)))
      ∂Measure.pi (fun _ : X ↦ ambient)) ≤ idealSeries D.integers (Fintype.card J - 1) := by
  classical
  let η := Measure.pi (fun _ : X ↦ ambient)
  let W (x : X → A) := D.contentIndex ambient i (fun j ↦ x (axes (.inr j)))
  let B := {I : Ideal D.integers // I.cardQuot ≠ 0}
  let N (I : B) : ℝ≥0∞ := I.val.cardQuot
  let k := Fintype.card J - 1
  by_cases htop : idealSeries D.integers k = ∞
  · exact le_top.trans_eq htop.symm
  have countable : Countable B := countable_univ_iff.1
    ((Summable.countable_support_ennreal htop).mono fun I _ ↦ by
      simp)
  let S (I : B) : Set (X → A) := {x | x ∈ D.idealBox axes I.val ∧ W x = N I ∧
    ambient (D.integers.subtype '' (I.val : Set D.integers)) = (N I)⁻¹}
  have cover : D.box (ι := X) 1 ≤ᵐ[η] ⋃ I, S I := by
    filter_upwards [hregular] with x hx
    intro hbox
    have hxO : ∀ k, x k ∈ D.integers := by simpa [box] using hbox
    let v (j : J) := x (axes (.inr j))
    have hv (j) : v j ∈ D.integers := hxO _
    have hi : IsUnit (v i) := hx hbox
    obtain ⟨c, r, hr, hrow, hret⟩ := hrows v hv hi
    have hci : c.val ∈ D.integers := by
      simpa using row_implication D.integers.toSubsemiring hr hrow
        (u := (1 : A)) (fun j ↦ by simpa using hv j)
    obtain ⟨I, hN, hset, hcard⟩ := hideal c hci
    refine Set.mem_iUnion.2 ⟨⟨I, hN⟩, ?_⟩
    refine ⟨Set.mem_univ_pi.2 ?_, ?_, ?_⟩
    · intro j
      obtain ⟨y, rfl⟩ := axes.surjective j
      cases y with
      | inl j => simpa only [Equiv.symm_apply_apply, Sum.elim_inl, SetLike.mem_coe] using hxO (axes (.inl j))
      | inr j =>
        have hmem : v j ∈ D.integers.subtype '' (I : Set D.integers) := hset ▸ hret j
        simpa only [Equiv.symm_apply_apply, Sum.elim_inr] using hmem
    · exact (D.contentIndex_eq_inv_modulus ambient i c (m c.val) hi hr hrow hret
        (measurable_const_mul _) hO (hmap c) hA).trans hcard.symm
    · change ambient _ = (I.cardQuot : ℝ≥0∞)⁻¹
      rw [hset, hcard, inv_inv]
      change ambient ((c⁻¹.val * ·) ⁻¹' (D.integers : Set A)) = _
      rw [← Measure.map_apply (measurable_const_mul _) hO, hmap, smul_apply, smul_eq_mul,
        hA, mul_one]
      exact Eq.symm (ENNReal.eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.mul_inv, map_one]))
  have hn : k + 1 = Fintype.card J := by
    have := Fintype.card_pos_iff.mpr (show Nonempty J from ⟨i⟩)
    dsimp [k]
    omega
  have piece (I : B) : (∫⁻ x in S I, W x ∂η) ≤ (N I)⁻¹ ^ k := by
    by_cases hvol : ambient (D.integers.subtype '' (I.val : Set D.integers)) = (N I)⁻¹
    · have hN₀ : N I ≠ 0 := Nat.cast_ne_zero.mpr I.property
      have hNfin : N I ≠ ∞ := ENNReal.natCast_ne_top _
      calc (∫⁻ x in S I, W x ∂η) ≤ ∫⁻ _ in S I, N I ∂η :=
              setLIntegral_mono measurable_const fun x hx ↦ hx.2.1.le
        _ ≤ N I * η (D.idealBox axes I.val) := by
              rw [setLIntegral_const]
              gcongr
              exact fun _ hx ↦ hx.1
        _ = (N I)⁻¹ ^ k := by
              rw [D.idealBox_volume ambient axes I.val hA, hvol, ← hn, pow_succ',
                ← mul_assoc, ENNReal.mul_inv_cancel hN₀ hNfin, one_mul]
    · have empty : S I = ∅ := Set.eq_empty_iff_forall_notMem.2 fun _ hx ↦ hvol hx.2.2
      simp [empty]
  exact (lintegral_mono_set' cover).trans ((lintegral_iUnion_le S W).trans (tsum_le_tsum piece))

end Quadric.ChartData
end CleanPeaches
