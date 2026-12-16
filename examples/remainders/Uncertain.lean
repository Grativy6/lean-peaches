import OriginalTravel

/-!
A label f names rows known to leave together. A label g on those labels
says which of them might share a supplier. An actual source may partition
each g-class arbitrarily, but must keep each f-class whole.
-/
namespace PrimeWorkshop.Uncertain
open CleanPeaches.Residue Classes Loss Sources
variable {ι σ τ β : Type*} [DecidableEq σ] [DecidableEq τ] [DecidableEq β]

/-- The second coordinate refines each possible supplier separately. -/
def split (g : σ → τ) (h : σ → β) (x : σ) := (g x,h x)

def singletonTest (g : σ → τ) (x : σ) := split g (fun i => decide (i = x))

def enough (g : σ → τ) (s t : Finset σ) (k : ℕ) :=
  t = s ∨ k < (t.image g).card

variable {f : ι → σ} {g : σ → τ} {v : ι → ℕ} {s t : Finset ι} {k : ℕ}
variable {a b : Finset σ}

omit [DecidableEq σ] in
/-- The next two lemmas work for any set of dissenters. -/
theorem sufficient (ok : enough g a b k) (h : σ → β) :
    min (k+1) (a.image (split g h)).card ≤ (b.image (split g h)).card := by
  rcases ok with rfl|lt
  · exact min_le_right ..
  have bound := Finset.card_image_le (s:=b.image (split g h)) (f:=Prod.fst)
  rw [Finset.image_image] at bound
  exact (min_le_left ..).trans (le_trans lt bound)

/-- To expose a failure it is enough to split off one omitted dissenter.
There is no need to enumerate all partitions of the input. -/
theorem necessary (sub : b ⊆ a)
    (ok : ∀ x ∈ a, min (k+1) (a.image (singletonTest g x)).card ≤
      (b.image (singletonTest g x)).card) : enough g a b k := by
  by_cases whole : a ⊆ b
  · exact Or.inl (Finset.Subset.antisymm sub whole)
  obtain ⟨x,hx,miss⟩ := Finset.not_subset.mp whole
  have absent : singletonTest g x x ∉ b.image (singletonTest g x) := by
    intro mem
    obtain ⟨y,hy,eq⟩ := Finset.mem_image.mp mem
    have e : y = x := by simpa [singletonTest,split] using congrArg Prod.snd eq
    exact miss (e ▸ hy)
  have lt := Finset.card_lt_card (show b.image (singletonTest g x) ⊂ a.image (singletonTest g x)
    from ⟨Finset.image_subset_image sub,fun bad => absent (bad (Finset.mem_image_of_mem _ hx))⟩)
  have e : b.image (singletonTest g x) = (b.image g).image (fun y => (y,false)) := by
    rw [Finset.image_image]
    exact Finset.image_congr fun y hy => by
      have ne : y ≠ x := by rintro rfl;exact miss hy
      simp [singletonTest,split,ne]
  have lower := ok x hx
  have upper := Finset.card_image_le (s:=b.image g) (f:=fun y => (y,false))
  rw [e] at lower lt
  right
  omega

/-- Test only the partition isolating each single known label in turn. -/
def safe (f : ι → σ) (g : σ → τ) (v : ι → ℕ) (s t : Finset ι) (k : ℕ) :=
  ∀ x ∈ s.image f, protects (singletonTest g x ∘ f) v s t k

theorem criterion (sub : t ⊆ s) :
    safe f g v s t k ↔ ∀ row ∈ states (s.toList.map v),
      enough g ((outside v s row).image f) ((outside v t row).image f) k := by
  classical
  constructor
  · intro ok row hr
    have inc : outside v t row ⊆ outside v s row := Finset.filter_subset_filter _ sub
    apply necessary (Finset.image_subset_image inc)
    intro x hx
    have hx' : x ∈ s.image f := Finset.image_subset_image (Finset.filter_subset ..) hx
    rw [Finset.image_image,Finset.image_image]
    exact (finite_sources _ sub).mp (ok x hx') row hr
  intro all x _
  apply (finite_sources _ sub).mpr
  intro row hr
  have h := sufficient (all row hr) (fun i => decide (i=x))
  rw [Finset.image_image,Finset.image_image] at h
  exact h

theorem arbitrary (sub : t ⊆ s) (ok : safe f g v s t k) (h : σ → β) :
    protects (split g h ∘ f) v s t k := by
  apply (finite_sources _ sub).mpr
  intro row mem
  have use := sufficient ((criterion sub).mp ok row mem) h
  rw [Finset.image_image,Finset.image_image] at use
  exact use

omit [DecidableEq σ] in
/-- When the full dissent set spans at most k possible suppliers,
every known label in it is required. Otherwise k+1 distinct possible
suppliers are necessary and sufficient. -/
theorem two_prices (sub : b ⊆ a) :
    enough g a b k ↔ if (a.image g).card ≤ k then b = a else k < (b.image g).card := by
  have le := Finset.card_le_card (Finset.image_subset_image (f:=g) sub)
  unfold enough
  split_ifs with h
  · exact or_iff_left (by omega)
  exact ⟨fun eq => eq.elim (fun e => by rw [e];omega) id,Or.inr⟩

end PrimeWorkshop.Uncertain
