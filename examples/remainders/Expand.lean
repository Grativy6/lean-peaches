import Uncertain

/-! A bound on the additional rows needed if a fixed source description
can later split. Here every row may be separated, with no access restriction. -/

namespace PrimeWorkshop.Expand
open CleanPeaches.Residue Loss Sources Classes Uncertain

variable {ι τ : Type*} [DecidableEq τ] (g : ι → τ)
variable {s t : Finset ι} {v : ι → ℕ} {k : ℕ}

/-- Reopen only those possible supplier groups already represented. -/
def expand (s t : Finset ι) : Finset ι := s.filter fun i => g i ∈ t.image g

theorem includes (sub : t ⊆ s) : t ⊆ expand g s t := fun _ h =>
  Finset.mem_filter.mpr ⟨sub h,Finset.mem_image_of_mem _ h⟩

theorem sufficient [DecidableEq ι] (sub : t ⊆ s) (ok : protects g v s t k) :
    safe id g v s (expand g s t) k := by
  classical
  apply (criterion (Finset.filter_subset ..)).mpr
  intro row hr
  have bound := (finite_sources g sub).mp ok row hr
  have le : outside v t row ⊆ outside v (expand g s t) row :=
    Finset.filter_subset_filter _ (includes g sub)
  have le' : outside v (expand g s t) row ⊆ outside v s row :=
    Finset.filter_subset_filter _ (Finset.filter_subset ..)
  simp only [Finset.image_id]
  by_cases many : k < ((outside v t row).image g).card
  · exact Or.inr (many.trans_le (Finset.card_le_card (Finset.image_subset_image le)))
  left
  apply Finset.Subset.antisymm le'
  have eq := Finset.eq_of_subset_of_card_le
    (Finset.image_subset_image (f:=g) (le.trans le')) (by omega)
  intro i hi
  have seen : g i ∈ (outside v t row).image g := by
    rw [eq]
    exact Finset.mem_image_of_mem _ hi
  obtain ⟨mem,dissent⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨mem,Finset.image_subset_image (Finset.filter_subset ..) seen⟩,dissent⟩

theorem price [DecidableEq ι] (s t : Finset ι) :
    (expand g s t).card + (s.image g).card ≤ t.card + s.card := by
  have sub : s.image g ⊆ t.image g ∪ (s \ expand g s t).image g := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    by_cases hit : g i ∈ t.image g
    · exact Finset.mem_union_left _ hit
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr
      ⟨hi, fun mem => hit (Finset.mem_filter.mp mem).2⟩))
  have le := (Finset.card_le_card sub).trans (Finset.card_union_le ..)
  have a := Finset.card_image_le (s:=t) (f:=g)
  have b := Finset.card_image_le (s:=s \ expand g s t) (f:=g)
  have es : expand g s t ⊆ s := Finset.filter_subset ..
  rw [Finset.card_sdiff_of_subset es] at b
  have := Finset.card_le_card es
  omega

/-- One uncertain two-row link among otherwise separate rows costs at most
one extra original relative to the known shared-source solution. -/
theorem one_link [DecidableEq ι] (sub : t ⊆ s) (ok : protects g v s t k)
    (one : s.card = (s.image g).card + 1) :
    ∃ u ⊆ s, t ⊆ u ∧ safe id g v s u k ∧ u.card ≤ t.card+1 := by
  refine ⟨expand g s t, Finset.filter_subset .., includes g sub, sufficient g sub ok,?_⟩
  have p := price g s t
  omega

end PrimeWorkshop.Expand
