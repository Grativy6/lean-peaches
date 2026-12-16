import Sources

/-! A row can have several routes. Each route requires all its names.
The routes are supplied data, with no independence assumption. -/
namespace PrimeWorkshop.Routes
open CleanPeaches.Residue Loss Classes

variable {ι σ : Type*} [DecidableEq σ]

abbrev Plans (ι σ : Type*) := ι → Finset (Finset σ)

def live (plans : Plans ι σ) (s : Finset ι) (gone : Finset σ) :=
  s.filter fun i => ∃ p ∈ plans i, Disjoint p gone

def keeps (plans : Plans ι σ) (v : ι → ℕ) (s t : Finset ι) (k : ℕ) :=
  ∀ gone : Finset σ, gone.card ≤ k → observe v (live plans t gone) = observe v (live plans s gone)

def stops (plans : Plans ι σ) (d : Finset ι) (gone : Finset σ) :=
  ∀ i ∈ d, ∀ p ∈ plans i, ¬Disjoint p gone

variable (plans : Plans ι σ) {v : ι → ℕ} {s t : Finset ι} {k : ℕ}

theorem blocked (gone : Finset σ) (m r : ℕ) :
    agree (observe v (live plans s gone)) m r ↔ stops plans (against v s m r) gone := by
  rw [reading]
  simp only [stops,live,against,Finset.mem_filter]
  grind

/-- The published finite list of tests still suffices when withdrawals overlap. -/
theorem test (sub : t ⊆ s) :
    keeps plans v s t k ↔ ∀ row ∈ states (s.toList.map v), ∀ gone : Finset σ, gone.card ≤ k →
      (stops plans (outside v t row) gone ↔ stops plans (outside v s row) gone) := by
  constructor
  · intro h row _ gone hg
    obtain ⟨m,r,pos,eq⟩ := realizable (s.toList.map v) row
    rw [identify eq sub,identify eq (Finset.Subset.refl _),← blocked,← blocked,h gone hg]
  · intro h gone hg
    apply (equality ..).mpr
    intro m _ r
    obtain ⟨row,mem,eq⟩ := captures (s.toList.map v) m r
    have ok := h row mem gone hg
    rw [blocked,blocked]
    rwa [identify eq sub,identify eq (Finset.Subset.refl _)] at ok

def present (d : Finset ι) := ∃ i ∈ d, (plans i).Nonempty

def shared (d : Finset ι) (a : σ) := ∀ i ∈ d, ∀ p ∈ plans i, a ∈ p

omit [DecidableEq σ] in
theorem none_gone (d : Finset ι) : stops plans d ∅ ↔ ¬ present plans d := by
  simp [stops,present,Finset.Nonempty]

theorem single (d : Finset ι) (a : σ) : stops plans d {a} ↔ shared plans d a := by
  simp [stops,shared]

/-- One withdrawal sees only initial presence and the names in every dissenting route. -/
theorem one_loss (sub : t ⊆ s) :
    keeps plans v s t 1 ↔ ∀ row ∈ states (s.toList.map v),
      (present plans (outside v t row) ↔ present plans (outside v s row)) ∧
      ∀ a, shared plans (outside v t row) a ↔ shared plans (outside v s row) a := by
  rw [test plans sub]
  constructor
  · intro h row hr
    constructor
    · simpa only [none_gone, not_iff_not] using h row hr ∅ (by simp)
    · intro a
      simpa only [single] using h row hr {a} (by simp)
  · intro h row hr gone hg
    by_cases e : gone = ∅
    · rw [e,none_gone,none_gone]
      exact not_congr (h row hr).1
    have size := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp e)
    obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp (show gone.card = 1 by omega)
    rw [single,single]
    exact (h row hr).2 a

def minimal (d : Finset ι) (gone : Finset σ) :=
  stops plans d gone ∧ ∀ u ⊂ gone, ¬ stops plans d u

omit [DecidableEq σ] in
theorem shrink {d : Finset ι} {gone : Finset σ} (h : stops plans d gone) :
    ∃ u ⊆ gone, minimal plans d u := by
  induction gone using Finset.strongInductionOn with
  | _ gone ih =>
    by_cases a : ∀ u ⊂ gone, ¬ stops plans d u
    · exact ⟨gone,Finset.Subset.refl _,h,a⟩
    push Not at a
    obtain ⟨u,sub,ok⟩ := a
    obtain ⟨p,le,m⟩ := ih u sub ok
    exact ⟨p,le.trans sub.1,m⟩

omit [DecidableEq σ] in
theorem grow {d : Finset ι} {u w : Finset σ} (h : stops plans d u) (sub : u ⊆ w) :
    stops plans d w :=
  fun i hi p hp q => h i hi p hp (Disjoint.mono_right sub q)

/-- Only test inclusion-minimal sets of names which silence the chosen dissenters. -/
theorem frontier (sub : t ⊆ s) :
    keeps plans v s t k ↔ ∀ row ∈ states (s.toList.map v), ∀ gone : Finset σ, gone.card ≤ k →
      minimal plans (outside v t row) gone → stops plans (outside v s row) gone := by
  rw [test plans sub]
  constructor
  · exact fun h row hr gone le a => (h row hr gone le).mp a.1
  intro h row hr gone le
  constructor
  · intro a
    obtain ⟨u,hu,m⟩ := shrink plans a
    exact grow plans (h row hr u ((Finset.card_le_card hu).trans le) m) hu
  · have inc : outside v t row ⊆ outside v s row := by
      intro i hi
      simp only [outside,Finset.mem_filter] at hi ⊢
      exact ⟨sub hi.1,hi.2⟩
    exact fun a i hi => a i (inc hi)

/-- One route of one name per row recovers the published source test. -/
theorem partition (g : ι → σ) (sub : t ⊆ s) :
    keeps (fun i => {{g i}}) v s t k ↔ ∀ row ∈ states (s.toList.map v),
      min (k+1) ((outside v s row).image g).card ≤ ((outside v t row).image g).card := by
  rw [← Sources.finite_sources g sub]
  simp [keeps,Sources.protects,live,Sources.live]

#print axioms test
#print axioms one_loss
#print axioms frontier
#print axioms partition

end PrimeWorkshop.Routes
