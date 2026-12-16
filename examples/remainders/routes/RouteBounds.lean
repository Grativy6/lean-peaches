import Routes

/-! Full and bounded comparisons of overlapping fallback routes.
An empty route survives any withdrawals. No routes never supply a witness. -/
namespace PrimeWorkshop.RouteBounds
open CleanPeaches.Residue PrimeWorkshop.Routes PrimeWorkshop.Classes

variable {ι σ : Type*} [DecidableEq σ]

def ways (plans : Plans ι σ) (d : Finset ι) := d.biUnion plans
def hit (paths : Finset (Finset σ)) (lost : Finset σ) :=
  ∀ q ∈ paths, ¬Disjoint q lost

def basis (paths : Finset (Finset σ)) :=
  paths.filter fun p => ∀ q ∈ paths, q ⊆ p → p ⊆ q

theorem stops_iff (plans : Plans ι σ) (d : Finset ι) (lost : Finset σ) :
    stops plans d lost ↔ hit (ways plans d) lost := by
  simp [stops,hit,ways]
  grind

theorem reach_basis {ps : Finset (Finset σ)} {p : Finset σ} (hp : p ∈ ps) :
    ∃ q ∈ basis ps, q ⊆ p := by
  induction p using Finset.strongInductionOn with
  | _ p ih =>
    by_cases h : ∀ q ∈ ps, q ⊆ p → p ⊆ q
    · exact ⟨p,Finset.mem_filter.mpr ⟨hp,h⟩,Finset.Subset.refl _⟩
    push Not at h
    obtain ⟨q,hq,sub,ne⟩ := h
    obtain ⟨r,hr,le⟩ := ih q ⟨sub,ne⟩ hq
    exact ⟨r,hr,le.trans sub⟩

theorem hit_basis (ps : Finset (Finset σ)) (lost : Finset σ) :
    hit (basis ps) lost ↔ hit ps lost := by
  constructor
  · intro small p hp dis
    obtain ⟨q,hq,sub⟩ := reach_basis hp
    exact small q hq (Disjoint.mono_left sub dis)
  exact fun h p hp => h p (Finset.mem_filter.mp hp).1

/-- To preserve p while hitting every selected path, we may take one
supplier outside p per path. Different paths may contribute the same name. -/
theorem expose (ps : Finset (Finset σ)) (p : Finset σ)
    (miss : ∀ q ∈ ps, ¬ q ⊆ p) :
    ∃ lost : Finset σ, Disjoint p lost ∧ hit ps lost ∧ lost.card ≤ ps.card := by
  induction ps using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simp [hit],by simp⟩
  | @insert q qs hq ih =>
    obtain ⟨u,mem,absent⟩ := Finset.not_subset.mp (miss q (Finset.mem_insert_self ..))
    obtain ⟨lost,dis,cuts,small⟩ := ih fun x hx => miss x (Finset.mem_insert_of_mem hx)
    refine ⟨insert u lost,?_,?_,?_⟩
    · rw [Finset.disjoint_insert_right]
      exact ⟨absent,dis⟩
    · intro x hx apart
      rcases Finset.mem_insert.mp hx with rfl|mem'
      · exact (Finset.disjoint_left.mp apart mem) (Finset.mem_insert_self ..)
      exact cuts x mem' (Disjoint.mono_right (Finset.subset_insert ..) apart)
    rw [Finset.card_insert_of_notMem hq]
    exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right small _)

/-- A bounded failure has a surviving full route and a withdrawal that
hits all selected alternatives while avoiding this route. -/
theorem bounded {ps qs : Finset (Finset σ)} (k : ℕ) :
    (∀ lost : Finset σ, lost.card ≤ k → hit qs lost → hit ps lost) ↔
    ∀ p ∈ basis ps, ∀ lost : Finset σ, lost.card ≤ k → Disjoint p lost →
      ¬hit (basis qs) lost := by
  constructor
  · intro ok p hp lost small dis cuts
    exact ok lost small ((hit_basis ..).mp cuts) p (Finset.mem_filter.mp hp).1 dis
  intro ok lost small cuts
  apply (hit_basis ..).mp
  exact fun p hp dis => ok p hp lost small dis ((hit_basis ..).mpr cuts)

/-- Once every loss size is in scope, the inclusion-minimal full routes
are exactly the routes that must still occur on the selected side. -/
theorem universal {ps qs : Finset (Finset σ)} (sub : qs ⊆ ps) :
    (∀ lost : Finset σ, hit qs lost → hit ps lost) ↔ basis ps ⊆ qs := by
  constructor
  · intro ok p hp
    by_contra miss
    obtain ⟨present,minimal⟩ := Finset.mem_filter.mp hp
    have bad (q) (hq : q ∈ qs) (le : q ⊆ p) : False := by
      have eq := Finset.Subset.antisymm le (minimal q (sub hq) le)
      exact miss (eq ▸ hq)
    obtain ⟨lost,dis,cuts,_⟩ := expose qs p bad
    exact ok lost cuts p present dis
  intro incl lost cuts
  apply (hit_basis ..).mp
  exact fun p hp => cuts p (incl hp)

/-- At most one witness per *distinct minimal* selected route is needed
to disprove a claim of protection against unrestricted withdrawals. -/
theorem saturates {ps qs : Finset (Finset σ)} (sub : qs ⊆ ps) :
    (∀ lost : Finset σ, lost.card ≤ (basis qs).card → hit qs lost → hit ps lost) ↔
    basis ps ⊆ qs := by
  constructor
  · intro ok p hp
    by_contra miss
    obtain ⟨present,minimal⟩ := Finset.mem_filter.mp hp
    have bad (q) (hq : q ∈ basis qs) (le : q ⊆ p) : False := by
      have mem := (Finset.mem_filter.mp hq).1
      have eq := Finset.Subset.antisymm le (minimal q (sub mem) le)
      exact miss (eq ▸ mem)
    obtain ⟨lost,dis,cuts,price⟩ := expose (basis qs) p bad
    exact ok lost price ((hit_basis ..).mp cuts) p present dis
  exact fun complete lost _ => (universal sub).mpr complete lost

variable (plans : Plans ι σ) {v : ι → ℕ} {s t : Finset ι}

theorem all_losses (sub : t ⊆ s) :
    (∀ k, keeps plans v s t k) ↔ ∀ row ∈ states (s.toList.map v),
      basis (ways plans (outside v s row)) ⊆ ways plans (outside v t row) := by
  classical
  have inc (row) : ways plans (outside v t row) ⊆ ways plans (outside v s row) := by
    intro p hp
    obtain ⟨i,hi,path⟩ := Finset.mem_biUnion.mp hp
    exact Finset.mem_biUnion.mpr ⟨i,Finset.filter_subset_filter _ sub hi,path⟩
  constructor
  · intro ok row mem
    apply (universal (inc row)).mp
    intro lost
    have h := (test plans sub).mp (ok lost.card) row mem lost le_rfl
    rw [stops_iff,stops_iff] at h
    exact h.mp
  intro cover k
  apply (test plans sub).mpr
  intro row mem lost _
  rw [stops_iff,stops_iff]
  exact ⟨(universal (inc row)).mpr (cover row mem) lost,fun cut p hp => cut p (inc row hp)⟩

end PrimeWorkshop.RouteBounds
