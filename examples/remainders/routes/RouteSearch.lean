import RoutePrice
import RouteChoice

/-! A loss search can reserve a full route p, then forget its suppliers in
the selected requirements. The search is over declared evidence only. -/
namespace PrimeWorkshop.RouteSearch
open RouteBounds RoutePrice

variable {σ : Type*} [DecidableEq σ] {p : Finset σ}
variable {ps qs : Finset (Finset σ)}

def remove (qs : Finset (Finset σ)) (p : Finset σ) :=
  basis (qs.image fun q => q \ p)

/-- When p is to survive, only the suppliers outside p can block a team. -/
theorem outside {lost : Finset σ} (reserved : Disjoint p lost) :
    hit (remove qs p) lost ↔ hit qs lost := by
  rw [remove, hit_basis]
  constructor
  · intro cuts q hq dis
    exact cuts _ (Finset.mem_image_of_mem _ hq)
      (Disjoint.mono_left Finset.sdiff_subset dis)
  intro cuts r hr dis
  obtain ⟨q,mem,rfl⟩ := Finset.mem_image.mp hr
  apply cuts q mem
  apply Finset.disjoint_left.mpr
  intro x hx h
  exact Finset.disjoint_left.mp dis (Finset.mem_sdiff.mpr
    ⟨hx,fun h' => Finset.disjoint_left.mp reserved h' h⟩) h

/-- Exact negative test implemented by the bounded reader. -/
theorem failure (ps qs : Finset (Finset σ)) (k : ℕ) :
    (∃ lost : Finset σ, lost.card ≤ k ∧ hit qs lost ∧ ¬hit ps lost) ↔
    ∃ p ∈ basis ps, ∃ lost : Finset σ, lost.card ≤ k ∧ Disjoint p lost ∧
      hit (remove qs p) lost := by
  constructor
  · rintro ⟨lost,small,cuts,openRoute⟩
    have h := mt (hit_basis ps lost).mp openRoute
    unfold hit at h
    push Not at h
    obtain ⟨p,mem,active⟩ := h
    exact ⟨p,mem,lost,small,active,(outside active).mpr cuts⟩
  rintro ⟨p,mem,lost,small,active,cuts⟩
  exact ⟨lost,small,(outside active).mp cuts,fun hitAll => (hit_basis ..).mpr hitAll p mem active⟩

/-- Even a non-maximal disjoint collection of untouched requirements
costs at least one new loss per member. -/
theorem lower {lost more : Finset σ} (inc : lost ⊆ more) (disjoint : Groups ps)
    (untouched : ∀ q ∈ ps, Disjoint q lost) (cut : hit ps more) :
    lost.card + ps.card ≤ more.card := by
  have new : hit ps (more \ lost) := by
    intro p mem dis
    apply cut p mem
    refine Finset.disjoint_left.mpr fun x hx hm => ?_
    exact Finset.disjoint_left.mp dis hx (Finset.mem_sdiff.mpr
      ⟨hm,Finset.disjoint_left.mp (untouched p mem) hx⟩)
  have bound := price disjoint new
  rw [Finset.card_sdiff_of_subset inc] at bound
  have := Finset.card_le_card inc
  omega

end PrimeWorkshop.RouteSearch
