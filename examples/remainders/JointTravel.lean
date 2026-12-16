import Uncertain

/-! One selection made before source links, destination and budget are chosen.
It is enough to combine the local conditions for uncertain links. -/
namespace PrimeWorkshop.JointTravel
open CleanPeaches.Continuation OriginalTravel Uncertain Sources
variable {ι P σ τ β : Type*} [DecidableEq ι] [DecidableEq P] [DecidableEq σ] [DecidableEq τ]
variable (d : Travel P) (r : ι → Row P ℕ) (f : ι → σ) (g : σ → τ)
variable {s t : Finset ι} {k : ℕ}

def jointly (s t : Finset ι) (k : ℕ) :=
  ∀ x : σ, carries d r (singletonTest g x ∘ f) s t k

def cell (s t : Finset ι) (i : ι) (k : ℕ) :=
  safe f g (fun j => (r j).label) (home d r s i) (localRows d r s t i) k

theorem local_test (sep : ∀ p q, d.step p q = 0 → p = q) (sub : t ⊆ s) :
    jointly d r f g s t k ↔ ∀ i ∈ s, cell d r f g s (group r t (point r i)) i k := by
  constructor
  · intro ok i hi x _
    exact (together d r _ sep sub).mp (ok x) i hi
  intro ok x
  apply (together d r _ sep sub).mpr
  intro i hi
  exact arbitrary (Finset.filter_subset ..) (ok i hi) (fun a => decide (a=x))

theorem any_partition [DecidableEq β] (sep : ∀ p q, d.step p q = 0 → p = q)
    (sub : t ⊆ s) (ok : jointly d r f g s t k) (h : σ → β) :
    carries d r (split g h ∘ f) s t k := by
  apply (together d r _ sep sub).mpr
  intro i hi
  exact arbitrary (Finset.filter_subset ..) ((local_test d r f g sep sub).mp ok i hi) h

/-- Price the joint feasible sets at each stop, not the separately optimal
selections for alternative histories. -/
theorem optimal (sep : ∀ p q, d.step p q = 0 → p = q)
    {allowed u : Finset ι} (eligible : allowed ⊆ s) (sub : t ⊆ allowed)
    (least : ∀ x ∈ s, ∀ w ⊆ group r allowed (point r x),
      cell d r f g s w x k → (group r t (point r x)).card ≤ w.card)
    (budget : u ⊆ allowed) (ok : jointly d r f g s u k) : t.card ≤ u.card := by
  have decompose (v : Finset ι) (hv : v ⊆ allowed) :
      v.card = ∑ p ∈ s.image (point r), (group r v p).card :=
    Finset.card_eq_sum_card_fiberwise (f:=point r) (s:=v) (t:=s.image (point r))
      (fun _ e => Finset.mem_image_of_mem _ (eligible (hv e)))
  rw [decompose t sub,decompose u budget]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
  exact least i hi _ (Finset.filter_subset_filter _ budget)
    ((local_test d r f g sep (budget.trans eligible)).mp ok i hi)

end PrimeWorkshop.JointTravel
