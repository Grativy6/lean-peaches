module

public import CleanPeaches.Layer.FinitePlace

/-! The layer retains just the yes/no scalar test for a unit scale.
The vector and row are fixed. We ask whether it is safe to certify all
coordinates. The return condition is equivalent to exact decodability,
and also to equality in the community volume bound. -/

open New New.Floors SemilocalField MeasureTheory Matrix
open scoped ENNReal

@[expose] public section

namespace CleanPeaches.Layer.FinitePlace
open CorpusReceipt

variable {A ι : Type} [SemilocalField A] [StarRing A] [P : IntegralPlace A]
  [Fintype ι]

def read (c : Aˣ) (u : Aˣ) : Prop := u.val ∈ rowScales c
def ask (v : ι → A) (u : Aˣ) : Prop := u.val ∈ allScales v
def silent (_ : Aˣ) : Unit := ()

variable {c : Aˣ} {v r : ι → A} {i : ι}

theorem yes_layer (c : Aˣ) : read c c⁻¹ := by
  change c.val * c⁻¹.val ∈ P.integers
  simp

/-- The sharp limit for a positive answer. -/
theorem permits_iff (hr : ∀ j, r j ∈ P.integers) (e : r ⬝ᵥ v = c.val) (u : Aˣ) :
    Permits (read c) silent (ask v) u ↔ read c u ∧ ask v c⁻¹ := by
  constructor
  · intro permit
    have hu : ask v u := sound permit
    have yes : read c u := row_only hr e hu
    exact ⟨yes,permit _ (propext (iff_of_true (yes_layer c) yes)) rfl⟩
  · rintro ⟨yes,test⟩ w same _
    have hw := same.mpr yes
    exact ((return_iff P.integers.toSubsemiring c v).mpr test) w.val hw

/-- A unit-entry hypothesis supplies an actual passing scale. This
keeps the counterexample below within the unit domain of the box proof. -/
theorem witness (hi : IsUnit (v i)) : ∃ u : Aˣ, ask v u := by
  obtain ⟨t,_,_,_,h,_⟩ := community_supplies_return hi
  exact ⟨t⁻¹,h⟩

theorem open_if_missing (hi : IsUnit (v i)) (hr : ∀ j, r j ∈ P.integers)
    (e : r ⬝ᵥ v = c.val) (gap : ¬ ask v c⁻¹) {u : Aˣ} (yes : read c u) :
    OpenAt (read c) silent (ask v) u := by
  obtain ⟨w,h⟩ := witness hi
  have hw : read c w := row_only hr e h
  exact ⟨fun a => gap ((permits_iff hr e u).mp a).2,
    fun a => a w (propext (iff_of_true hw yes)) rfl h⟩

theorem exact_iff_return (hi : IsUnit (v i)) (hr : ∀ j, r j ∈ P.integers)
    (e : r ⬝ᵥ v = c.val) :
    Decodes (read c) (ask v) silent ↔ ask v c⁻¹ := by
  constructor
  · intro h
    obtain ⟨w,hw⟩ := witness hi
    exact ((permits_iff hr e w).mp (((exact_iff ..).mp h w).mp hw)).2
  · intro ret
    refine (exact_iff ..).mpr fun u => ?_
    exact ⟨fun h => (permits_iff hr e u).mpr ⟨row_only hr e h,ret⟩,fun h => sound h⟩

/-- The claim the caller wants to make holds exactly when the volume
bound is tight. This is a local statement about the same fixed row. -/
theorem volume_eq_iff_permitted (hi : IsUnit (v i)) (hr : ∀ j, r j ∈ P.integers)
    (e : r ⬝ᵥ v = c.val) : P.contentIndex i v = (P.modulus c)⁻¹ ↔
      ∀ u : Aˣ, read c u → Permits (read c) silent (ask v) u := by
  have observed : Decodes (read c) (read c) silent :=
    (decodes_iff ..).mpr fun _ _ same _ => same
  rw [←do_not_claim_more_than_the_layer_permits (ask v) observed,volume_eq_iff_return hi hr e]
  exact ⟨fun test u hu => sound ((permits_iff hr e u).mpr ⟨hu,test⟩),
    fun ok => ok c⁻¹ (yes_layer c)⟩

theorem volume_eq_iff_decodes (hi : IsUnit (v i)) (hr : ∀ j, r j ∈ P.integers)
    (e : r ⬝ᵥ v = c.val) :
    P.contentIndex i v = (P.modulus c)⁻¹ ↔ Decodes (read c) (ask v) silent :=
  (volume_eq_iff_return hi hr e).trans (exact_iff_return hi hr e).symm

/-- The witness from the actual RH construction operates at the
equality layer. The reader may therefore use the scalar test exactly. -/
theorem at_11880 (hi : IsUnit (v i)) :
    ∃ c : Aˣ, ∃ r : ι → A, (∀ j, r j ∈ P.integers) ∧ r ⬝ᵥ v = c.val ∧
      Decodes (read c) (ask v) silent ∧
      (∀ u : Aˣ, read c u → Permits (read c) silent (ask v) u) ∧
      P.contentIndex i v = (P.modulus c)⁻¹ := by
  obtain ⟨t,r,hr,eq,_,mass⟩ := community_supplies_return hi
  exact ⟨t,r,hr,eq,(volume_eq_iff_decodes hi hr eq).mp mass,
    (volume_eq_iff_permitted hi hr eq).mp mass,mass⟩

end CleanPeaches.Layer.FinitePlace
