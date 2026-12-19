import SignedGap

/- Start with all admissible nonzero displacements from a single
   reference. Forget only positive scale. This quotient uses no
   angle, norm, path order or circle in its definition. -/
noncomputable section
namespace CircleOfGaps
open SignedGap OneReport NormedSpace

def Allowed (t : ℝ) := {z : ℂ // legal (base t + z) ∧ z ≠ 0}

instance (t : ℝ) : TopologicalSpace (Allowed t) :=
  inferInstanceAs (TopologicalSpace {z : ℂ // legal (base t + z) ∧ z ≠ 0})

def rays (t : ℝ) : Setoid (Allowed t) where
  r a b := ∃ k : ℝ, 0 < k ∧ k • a.val = b.val
  iseqv := by
    constructor
    · exact fun a => ⟨1, one_pos, one_smul ℝ a.val⟩
    · rintro a b ⟨k,hk,e⟩
      exact ⟨k⁻¹, inv_pos.mpr hk, e ▸ inv_smul_smul₀ hk.ne' a.val⟩
    · rintro a b c ⟨k,hk,e⟩ ⟨l,hl,d⟩
      exact ⟨l*k, mul_pos hl hk, by rw [mul_smul,e,d]⟩

def bearing {t : ℝ} (g : Allowed t) : Circle :=
  ⟨NormedSpace.normalize g.val,mem_sphere_zero_iff_norm.mpr (norm_normalize g.property.2)⟩

theorem same_bearing {t : ℝ} (a b : Allowed t) :
    (rays t).r a b ↔ bearing a = bearing b := by
  rw [← Circle.coe_inj]
  change _ ↔ NormedSpace.normalize a.val = NormedSpace.normalize b.val
  rw [← sameRay_iff_normalize_eq_of_ne a.property.2 b.property.2]
  constructor
  · rintro ⟨k,hk,h⟩
    rw [← h]
    exact SameRay.sameRay_pos_smul_right _ hk
  · intro h
    exact h.exists_pos_left a.property.2 b.property.2

theorem bearing_continuous (t : ℝ) : Continuous (bearing (t:=t)) := by
  have hv : Continuous (fun a : Allowed t => a.val) := continuous_subtypeVal
  have h := hv.norm.inv₀ (fun a => norm_ne_zero_iff.mpr a.property.2)
  exact (h.smul hv).subtype_mk _

def pick {t : ℝ} (ht : small t) (u : Circle) : Allowed t :=
  ⟨t^2 • (u:ℂ), (other_valid 0 u.norm_coe ht).1,
    smul_ne_zero (pow_pos ht.1 _).ne' u.coe_ne_zero⟩

theorem pick_continuous {t : ℝ} (ht : small t) : Continuous (pick ht) := by
  have hu : Continuous (fun u : Circle => (u:ℂ)) := continuous_subtypeVal
  have hs : Continuous (fun _ : Circle => (t^2 : ℝ)) := continuous_const
  have he : Continuous (fun u : Circle => t^2 • (u:ℂ)) := hs.smul hu
  exact he.subtype_mk (fun u => (pick ht u).property)

theorem pick_bearing {t : ℝ} (ht : small t) (u : Circle) :
    bearing (pick ht u) = u := by
  apply Circle.ext
  change NormedSpace.normalize (t^2 • (u:ℂ)) = (u:ℂ)
  rw [normalize_smul_of_pos (pow_pos ht.1 _), normalize_eq_self_of_norm_eq_one u.norm_coe]

/-- The positive-ray quotient of admissible displacements has the
    topology of the usual unit circle, with the sign retained. -/
def gapCircle {t : ℝ} (ht : small t) : Quotient (rays t) ≃ₜ Circle where
  toFun := Quotient.lift bearing (fun a b h => (same_bearing a b).mp h)
  invFun := fun u => Quotient.mk (rays t) (pick ht u)
  left_inv := by
    intro q
    refine Quotient.inductionOn q (fun a => ?_)
    change Quotient.mk (rays t) (pick ht (bearing a)) = Quotient.mk (rays t) a
    exact Quotient.sound ((same_bearing _ _).mpr (pick_bearing ht _))
  right_inv := fun u => pick_bearing ht u
  continuous_toFun := continuous_quot_lift _ (bearing_continuous t)
  continuous_invFun := (continuous_quotient_mk' (s:=rays t)).comp (pick_continuous ht)

theorem earned_circle {t : ℝ} (ht : small t) : Nonempty (Quotient (rays t) ≃ₜ Circle) :=
  ⟨gapCircle ht⟩

theorem read_class {t : ℝ} (ht : small t) (g : Allowed t) :
    gapCircle ht (Quotient.mk (rays t) g) = bearing g := rfl

theorem not_identified {t : ℝ} (a b : Allowed t) (h : b.val = -a.val) :
    Quotient.mk (rays t) a ≠ Quotient.mk (rays t) b := by
  intro e
  have d := (same_bearing a b).mp (Quotient.exact e)
  have hneg : bearing b = -bearing a := by
    apply Circle.ext
    rw [Circle.coe_neg]
    change NormedSpace.normalize b.val = -NormedSpace.normalize a.val
    rw [h,normalize_neg]
  exact Circle.neg_ne_self (bearing a) (hneg.symm.trans d.symm)

end CircleOfGaps
