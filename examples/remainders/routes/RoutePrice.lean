import RouteBounds

/-! How many withdrawals can two distinct groupings survive before a yes/no
test distinguishes them? Routes in each grouping are nonempty and disjoint.
No common width, participant list or route count is assumed. -/
namespace PrimeWorkshop.RoutePrice
open RouteBounds

variable {σ : Type*} [DecidableEq σ]

structure Groups (s : Finset (Finset σ)) : Prop where
  active : ∀ p ∈ s, p.Nonempty
  apart : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → Disjoint p q

variable {s t : Finset (Finset σ)}

omit [DecidableEq σ] in
theorem price (groups : Groups s) {gone : Finset σ} (all : hit s gone) :
    s.card ≤ gone.card := by
  have existsName (p : ↥s) : ∃ a : ↥gone, a.val ∈ p.val := by
    have h := all _ p.property
    rw [Finset.disjoint_left] at h
    push Not at h
    obtain ⟨x,hp,hg⟩ := h
    exact ⟨⟨x,hg⟩,hp⟩
  choose f hf using existsName
  apply Finset.card_le_card_of_injective (f:=f)
  intro p q e
  apply Subtype.ext
  by_contra neq
  have sep := groups.apart _ p.property _ q.property neq
  exact Finset.disjoint_left.mp sep (hf p) (by rw [e];exact hf q)

theorem attain (groups : Groups s) : ∃ gone, hit s gone ∧ gone.card = s.card := by
  obtain ⟨gone,_,cut,le⟩ := expose s ∅ (fun p hp sub => by
    obtain ⟨x,hx⟩ := groups.active p hp
    exact Finset.notMem_empty x (sub hx))
  exact ⟨gone,cut,le_antisymm le (price groups cut)⟩

/-- Once a successful cut of minimum size is known, exchange one name for b.
The new cut still works exactly when b belongs to that same route. -/
theorem exchange (hs : Groups s) {gone : Finset σ}
    (cuts : hit s gone) (size : gone.card = s.card)
    {p : Finset σ} (hp : p ∈ s) {a : σ} (ha : a ∈ gone) (belongs : a ∈ p) (b : σ) :
    hit s (insert b (gone.erase a)) ↔ b ∈ p := by
  have others (q) (hq : q ∈ s) (ne : q ≠ p) : ¬Disjoint q (gone.erase a) := by
    have misses := Finset.disjoint_right.mp (hs.apart q hq p hp ne) belongs
    intro dis
    apply cuts q hq
    exact Finset.disjoint_left.mpr fun x hx hg =>
      Finset.disjoint_left.mp dis hx
        (Finset.mem_erase.mpr ⟨fun eq => misses (eq ▸ hx),hg⟩)
  constructor
  · intro success
    by_contra miss
    have old : hit s (gone.erase a) := by
      intro q hq
      by_cases eq : q = p
      · subst q
        exact fun dis => success _ hp (Finset.disjoint_insert_right.mpr ⟨miss,dis⟩)
      exact others q hq eq
    have le := price hs old
    have lt := Finset.card_erase_lt_of_mem ha
    omega
  intro mem q hq dis
  rcases Finset.disjoint_insert_right.mp dis with ⟨nb,d⟩
  exact others _ hq (fun eq => nb (eq.symm ▸ mem)) d

/-- The finite comparison can be localized to one minimum cut and
substitutions into it. -/
theorem identify (hs : Groups s) (ht : Groups t) {gone : Finset σ}
    (cs : hit s gone) (ct : hit t gone) (ss : gone.card = s.card) (st : gone.card = t.card)
    (same : ∀ a ∈ gone, ∀ b, hit s (insert b (gone.erase a)) ↔
      hit t (insert b (gone.erase a))) : s = t := by
  apply Finset.eq_of_subset_of_card_le _ (by omega)
  intro p hp
  have h := cs _ hp
  rw [Finset.disjoint_left] at h
  push Not at h
  obtain ⟨a,ap,ag⟩ := h
  have qt : ∃ q ∈ t, a ∈ q := by
    by_contra! absent
    have smaller : hit t (gone.erase a) := by
      intro q hq dis
      apply ct q hq
      exact Finset.disjoint_left.mpr fun x hx hg =>
        Finset.disjoint_left.mp dis hx (Finset.mem_erase.mpr
          ⟨fun e => absent q hq (e ▸ hx),hg⟩)
    have le := price ht smaller
    have lt := Finset.card_erase_lt_of_mem ag
    omega
  obtain ⟨q,hq,aq⟩ := qt
  have e : p = q := by
    ext b
    exact (exchange hs cs ss hp ag ap b).symm.trans
      ((same a ag b).trans (exchange ht ct st hq ag aq b))
  exact e.symm ▸ hq

/-- With different route counts a minimum cut of the smaller family
suffices. With equal counts, at most one substitution exposes a difference.
The loss count prices the size of the tested set, not the number of probes. -/
theorem threshold (hs : Groups s) (ht : Groups t) (ne : s ≠ t) (k : ℕ) :
    (∀ gone : Finset σ, gone.card ≤ k → (hit s gone ↔ hit t gone)) ↔
    k < min s.card t.card := by
  constructor
  · intro eq
    by_contra! limit
    obtain ⟨p,ps,sp⟩ := attain hs
    obtain ⟨q,qt,tq⟩ := attain ht
    have same : s.card = t.card := by
      rcases lt_trichotomy s.card t.card with lt|e|gt
      · have le := price ht ((eq p (by omega)).mp ps)
        omega
      · exact e
      have le := price hs ((eq q (by omega)).mpr qt)
      omega
    apply ne (identify hs ht ps ((eq p (by omega)).mp ps) sp (by omega) ?_)
    intro a ha b
    apply eq
    have insert := Finset.card_insert_le b (p.erase a)
    have erase := Finset.card_erase_lt_of_mem ha
    omega
  intro small gone le
  exact iff_of_false (fun cut => by have := price hs cut;omega)
    (fun cut => by have := price ht cut;omega)

end PrimeWorkshop.RoutePrice
