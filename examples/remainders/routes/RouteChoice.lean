import RouteBounds

/-! A finite list of necessary sets can certify a global minimum before
every possible loss has been enumerated. We verify candidate sufficiency
separately. -/
namespace PrimeWorkshop.RouteChoice
open CleanPeaches.Residue Routes RouteBounds Classes

variable {ι σ γ : Type*} [DecidableEq σ]
variable (rules : γ → Plans ι σ) (v : ι → ℕ) (s : Finset ι) (k : ℕ)

def works (t : Finset ι) := ∀ c : γ, keeps (rules c) v s t k

/-- For one source history, one arithmetic test and one particular loss,
at least one of these surviving objections is needed if any exist. -/
noncomputable def ask (c : γ) (row : Record) (lost : Finset σ) :=
  live (rules c) (outside v s row) lost

def required (d : Finset ι) :=
  d.Nonempty ∧ ∃ (c : γ) (row : Record) (lost : Finset σ),
    row ∈ states (s.toList.map v) ∧ lost.card ≤ k ∧ d = ask rules v s c row lost

def meets (t d : Finset ι) := ∃ i ∈ d, i ∈ t

theorem runnable (p : Plans ι σ) (d : Finset ι) (lost : Finset σ) :
    (live p d lost).Nonempty ↔ ¬ stops p d lost := by
  simp [live,stops,Finset.Nonempty]

theorem selection {t : Finset ι} (sub : t ⊆ s) (c : γ) (row : Record) (lost : Finset σ) :
    meets t (ask rules v s c row lost) ↔ ¬stops (rules c) (outside v t row) lost := by
  classical
  rw [←runnable]
  simp only [meets,ask,live,Finset.Nonempty,Finset.mem_filter,outside]
  simp only [Finset.subset_iff] at sub
  grind

/-- The sets can come from different possible histories. One selection
must meet the requirements they jointly impose. -/
theorem all_tests {t : Finset ι} (sub : t ⊆ s) :
    works rules v s k t ↔ ∀ d, required rules v s k d → meets t d := by
  constructor
  · rintro ok d ⟨active,c,row,lost,inList,size,rfl⟩
    rw [selection rules v s sub]
    exact fun cut => (runnable ..).mp active (((test _ sub).mp (ok c) row inList lost size).mp cut)
  intro all c
  apply (test _ sub).mpr
  intro row hr lost size
  constructor
  · intro cut
    by_contra missed
    have nonempty := (runnable ..).mpr missed
    have hit := all _ ⟨nonempty,c,row,lost,hr,size,rfl⟩
    exact ((selection rules v s sub ..).mp hit) cut
  intro cut i h
  have inc : outside v t row ⊆ outside v s row := by
    classical
    exact Finset.filter_subset_filter _ sub
  exact cut i (inc h)

/-- Every failure is a new necessary constraint, disjoint from the candidate. -/
theorem new_test {t : Finset ι} (sub : t ⊆ s) (failed : ¬ works rules v s k t)
    (known : Finset (Finset ι)) (tried : ∀ d ∈ known, meets t d) :
    ∃ d, required rules v s k d ∧ d ∉ known ∧ ¬ meets t d := by
  rw [all_tests rules v s k sub] at failed
  push Not at failed
  obtain ⟨d,req,miss⟩ := failed
  exact ⟨d,req,fun h => miss (tried d h),miss⟩

/-- A smallest selection for a possibly incomplete set of necessary tests
is globally optimal if it passes the full comparison. -/
theorem certificate {allowed t : Finset ι} (eligible : allowed ⊆ s)
    (candidate : t ⊆ allowed) (verified : works rules v s k t)
    (known : Finset (Finset ι)) (valid : ∀ d ∈ known, required rules v s k d)
    (least : ∀ u ⊆ allowed, (∀ d ∈ known, meets u d) → t.card ≤ u.card) :
    t ⊆ allowed ∧ works rules v s k t ∧ ∀ u ⊆ allowed, works rules v s k u → t.card ≤ u.card := by
  refine ⟨candidate,verified,?_⟩
  intro u sub ok
  exact least u sub (fun d mem =>
    (all_tests rules v s k (sub.trans eligible)).mp ok d (valid d mem))

omit [DecidableEq σ] in
/-- When testing a candidate, any loss that silences all remaining routes
has to remove a member of the particular route currently in hand. -/
theorem branch {ps : Finset (Finset σ)} {q : Finset σ} (mem : q ∈ ps)
    {gone next : Finset σ} (active : Disjoint q gone) (cut : hit ps next) :
    ∃ a ∈ q, a ∈ next ∧ a ∉ gone := by
  have no := cut q mem
  rw [Finset.disjoint_left] at no
  push Not at no
  obtain ⟨a,ha,hb⟩ := no
  exact ⟨a,ha,hb,Finset.disjoint_left.mp active ha⟩

end PrimeWorkshop.RouteChoice
