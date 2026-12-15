import Classes

/-! The unit of loss can be any supplied partition of the original row IDs.
The mathematics cannot infer this partition from matching readings. -/
namespace PrimeWorkshop.Sources
open CleanPeaches.Residue Loss Classes

variable {ι σ : Type*} [DecidableEq σ]

def live (g : ι → σ) (s : Finset ι) (gone : Finset σ) :=
  s.filter fun i => g i ∉ gone

def protects (g : ι → σ) (v : ι → ℕ) (s t : Finset ι) (k : ℕ) :=
  ∀ gone : Finset σ, gone.card ≤ k → observe v (live g t gone) = observe v (live g s gone)

variable (g : ι → σ) {s t : Finset ι} {v : ι → ℕ} {k : ℕ}

theorem covered (gone : Finset σ) (m r : ℕ) :
    agree (observe v (live g s gone)) m r ↔ (against v s m r).image g ⊆ gone := by
  rw [reading,Finset.image_subset_iff]
  simp only [live,Finset.mem_filter,against]
  grind

theorem count_sources (sub : t ⊆ s) :
    protects g v s t k ↔ ∀ m, 0 < m → ∀ r,
      min (k+1) ((against v s m r).image g).card ≤ ((against v t m r).image g).card := by
  have le (m r) := Finset.image_subset_image (f:=g) (fewer v sub m r)
  constructor
  · intro h m pos r
    by_cases size : ((against v t m r).image g).card ≤ k
    · have atR := (equality ..).mp (h _ size) m pos r
      rw [covered,covered] at atR
      exact (min_le_right _ _).trans (Finset.card_le_card (atR.mp (Finset.Subset.refl _)))
    omega
  · intro h gone size
    apply (equality ..).mpr
    intro m pos r
    rw [covered,covered]
    refine ⟨fun short => ?_,fun all => (le m r).trans all⟩
    have lower := h m pos r
    have upper := (Finset.card_le_card short).trans size
    have same := Finset.eq_of_subset_of_card_le (le m r) (by omega)
    rwa [←same]

theorem finite_sources (sub : t ⊆ s) :
    protects g v s t k ↔ ∀ row ∈ states (s.toList.map v),
      min (k+1) ((outside v s row).image g).card ≤ ((outside v t row).image g).card := by
  rw [count_sources g sub]
  constructor
  · intro h row _
    obtain ⟨m,r,pos,eq⟩ := realizable (s.toList.map v) row
    rw [identify eq (Finset.Subset.refl _),identify eq sub]
    exact h m pos r
  · intro h m _ r
    obtain ⟨row,mem,eq⟩ := captures (s.toList.map v) m r
    have ok := h row mem
    rwa [identify eq (Finset.Subset.refl _),identify eq sub] at ok

theorem single [DecidableEq ι] (s t : Finset ι) :
    protects id v s t k ↔ keeps v s t k := by
  have eq (u gone : Finset ι) : live id u gone = u \ gone := by
    ext i
    simp [live]
  simp only [protects,keeps,eq]

end PrimeWorkshop.Sources
