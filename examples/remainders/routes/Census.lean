import Routes

/-! One fixed route for each report. Complete survival counts identify
multiplicities of exact requirements within one value class. -/
namespace PrimeWorkshop.Census
open Finset
variable {ι κ σ : Type*} [DecidableEq σ]

def exactNeeds (s : Finset ι) (need : ι → Finset σ) (u : Finset σ) :=
  #{i ∈ s | need i = u}

def available (s : Finset ι) (need : ι → Finset σ) (w : Finset σ) :=
  #{i ∈ s | need i ⊆ w}

theorem total (s : Finset ι) (need : ι → Finset σ) (w : Finset σ) :
    ∑ u ∈ w.powerset, exactNeeds s need u = available s need w := by
  simpa only [exactNeeds,mem_powerset,available] using
    sum_card_fiberwise_eq_card_filter s w.powerset need

theorem same {s : Finset ι} {t : Finset κ} {lhs : ι → Finset σ} {rhs : κ → Finset σ} :
    (∀ w, available s lhs w = available t rhs w) ↔
    (∀ u, exactNeeds s lhs u = exactNeeds t rhs u) := by
  constructor
  · intro counts u
    induction u using Finset.strongInductionOn with
    | _ u ih =>
      have mem : u ∈ u.powerset := mem_powerset.mpr (Subset.refl _)
      have rest : ∑ w ∈ u.powerset.erase u, exactNeeds s lhs w =
          ∑ w ∈ u.powerset.erase u, exactNeeds t rhs w := by
        apply sum_congr rfl
        intro w hw
        obtain ⟨ne,le⟩ := mem_erase.mp hw
        exact ih w (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp le,ne⟩)
      have eq := counts u
      rw [← total,← total,← sum_erase_add _ _ mem,← sum_erase_add _ (exactNeeds t rhs) mem,
          rest] at eq
      exact Nat.add_left_cancel eq
  intro h w
  rw [← total,← total]
  exact sum_congr rfl (fun u _ => h u)

theorem complement [Fintype σ] (s : Finset ι) (need : ι → Finset σ) (gone : Finset σ) :
    (Routes.live (fun i => {need i}) s gone).card = available s need (univ \ gone) := by
  have matchSet (i : ι) : Disjoint (need i) gone ↔ need i ⊆ univ \ gone := by
    simp [Finset.disjoint_left,Finset.subset_iff]
  simp [Routes.live,available,matchSet]

#print axioms total
#print axioms same
#print axioms complement

end PrimeWorkshop.Census
