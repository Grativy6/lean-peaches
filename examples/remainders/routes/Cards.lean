import Routes

/-! One zero on its own supplier and a set of ones.
A bypass lists suppliers a report can do without. -/
namespace PrimeWorkshop.Cards
open CleanPeaches.Residue Loss Routes
variable {ι σ : Type*} [DecidableEq ι] [DecidableEq σ] [Fintype σ]

def deck (s : Finset ι) := insert none (s.image some)
def value : Option ι → ℕ
  | none => 0
  | some _ => 1

def routes (b : ι → Finset σ) : Plans (Option ι) (Option σ)
  | none => {{none}}
  | some i => {(Finset.univ \ b i).image some}

def covers (b : ι → Finset σ) (s : Finset ι) := ∀ a, ∃ i ∈ s, a ∈ b i

variable (b : ι → Finset σ) (s t : Finset ι)

omit [DecidableEq ι] in
theorem reports (u : Finset (Option ι)) (m r : ℕ) :
    agree (observe value u) m r ↔
    (none ∈ u → 0 = r) ∧ ((∃ i, some i ∈ u) → 1 % m = r) := by
  rw [reading]
  constructor
  · intro h
    exact ⟨by simpa [value] using h none,fun ⟨i,hi⟩ => h _ hi⟩
  · rintro ⟨hz,ho⟩ (_ | i) h
    · simpa [value] using hz h
    · exact ho ⟨i,h⟩

theorem zero_required (u : Finset (Option ι))
    (ok : Routes.keeps (routes b) value (deck s) u 1) : none ∈ u := by
  by_contra miss
  have h := (equality ..).mp (ok ∅ (by simp)) 2 (by decide) 1
  have pos : agree (observe value (live (routes b) u ∅)) 2 1 := by
    rw [reports]
    simp [live,miss]
  have bad := ((reports ..).mp (h.mp pos)).1
  simp [live,routes,deck] at bad

theorem rescue (a : σ) (m r : ℕ) :
    agree (observe value (live (routes b) (deck s) {some a})) m r ↔
    0 = r ∧ ((∃ i ∈ s, a ∈ b i) → 1 % m = r) := by
  rw [reports]
  simp [live,routes,deck]

theorem other (gone : Finset (Option σ)) (h : gone = ∅ ∨ gone = {none})
    (hs : s.Nonempty) (m r : ℕ) :
    agree (observe value (live (routes b) (deck s) gone)) m r ↔
    (none ∉ gone → 0 = r) ∧ 1 % m = r := by
  rw [reports]
  rcases h with rfl|rfl <;> simp [live,routes,deck,show ∃ i, i ∈ s from hs]

/-- If the full deck covers the named losses then a fixed selection with the
zero card preserves every remainder exactly when its bypasses cover them too. -/
theorem criterion [Nonempty σ] (h : covers b s) :
    Routes.keeps (routes b) value (deck s) (deck t) 1 ↔ covers b t := by
  constructor
  · intro ok a
    have q := (equality ..).mp (ok {some a} (by simp)) 2 (by decide) 0
    rw [rescue,rescue] at q
    simpa [h a] using q
  intro ht gone le
  obtain ⟨a⟩ := ‹Nonempty σ›
  have aux (w : gone = ∅ ∨ gone = {none}) :
      observe value (live (routes b) (deck t) gone) =
      observe value (live (routes b) (deck s) gone) := by
    apply (equality ..).mpr
    intro m _ r
    obtain ⟨i,hi,_⟩ := h a
    obtain ⟨j,hj,_⟩ := ht a
    rw [other b t gone w ⟨j,hj⟩,other b s gone w ⟨i,hi⟩]
  by_cases e : gone = ∅
  · exact aux (.inl e)
  have pos := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp e)
  obtain ⟨u,he⟩ := Finset.card_eq_one.mp (show gone.card = 1 by omega)
  cases u with
  | none => exact aux (.inr he)
  | some x =>
    subst gone
    apply (equality ..).mpr
    intro m _ r
    rw [rescue,rescue]
    simp [h x,ht x]

#print axioms zero_required
#print axioms criterion

end PrimeWorkshop.Cards
