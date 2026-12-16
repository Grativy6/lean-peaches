import Routes

/-! Even *all* counts can agree if one original admits alternative routes.
All reports in this file carry the same value. -/
namespace PrimeWorkshop.Choices
open Finset Routes
variable {I : Type*} [DecidableEq I] [Fintype I]

def spread : Plans I I := fun i => {univ.erase i}
def pooled (z : I) : Plans I I :=
  fun i => if i = z then univ.image (fun a => univ.erase a) else {univ}

variable (z : I) (s g : Finset I)

theorem avoids (i : I) :
    Disjoint (univ.erase i) g ↔ ∀ a ∈ g, a = i := by
  simp [Finset.disjoint_left]
  grind

theorem spread_live (i : I) : i ∈ live spread s g ↔ i ∈ s ∧ ∀ a ∈ g, a = i := by
  simp [live,spread,avoids]

theorem pooled_live (i : I) : i ∈ live (pooled z) s g ↔ i ∈ s ∧
    (if i = z then ∃ j, ∀ a ∈ g, a = j else g = ∅) := by
  rw [live,mem_filter]
  by_cases e : i = z <;> simp [pooled,e,avoids]
  intro _
  rw [Finset.disjoint_right,eq_empty_iff_forall_notMem]
  simp

theorem at_one (a : I) :
    live spread univ {a} = {a} ∧ live (pooled z) univ {a} = {z} := by
  constructor
  · ext i
    simp [spread_live,eq_comm]
  · ext i
    by_cases h : i = z <;> simp [pooled_live,h]

theorem pooled_first (hz : z ∈ s) (i : I) (hi : i ∈ live (pooled z) s g) :
    z ∈ live (pooled z) s g := by
  rw [pooled_live, ite_eq_left rfl]
  refine ⟨hz,?_⟩
  have hi' := ((pooled_live z s g i).mp hi).2
  split at hi'
  · exact hi'
  · exact ⟨z,by simp [hi']⟩

/-- At least two losses erase every report, even when alternatives are present. -/
theorem equal_counts :
    (live spread univ g).card = (live (pooled z) univ g).card := by
  by_cases e : g = ∅
  · have q : live (pooled z) univ g = univ := by
      ext i
      simp [pooled_live,e]
      exact fun _ => ⟨z⟩
    rw [q]
    simp [live,spread,e]
  by_cases k : g.card = 1
  · obtain ⟨a,rfl⟩ := card_eq_one.mp k
    simp [(at_one z a).1,(at_one z a).2]
  have bad (i : I) (all : ∀ a ∈ g, a = i) : False := by
    have le : g ⊆ {i} := fun a h => mem_singleton.mpr (all a h)
    have pos := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp e)
    have cap := card_le_card le
    simp at cap
    omega
  have left : live spread univ g = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    exact fun i h => bad i ((spread_live _ _ i).mp h).2
  have right : live (pooled z) univ g = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i h
    have q := ((pooled_live z univ g i).mp h).2
    split at q
    · obtain ⟨j,hj⟩ := q
      exact bad j hj
    · exact e q
  rw [left,right]

/-- With a single value, preserving the record is equivalent to keeping
a report whenever any survives. -/
def enough (p : Plans I I) (t : Finset I) (k : ℕ) :=
  ∀ u : Finset I, u.card ≤ k → (live p univ u).Nonempty → (live p t u).Nonempty

theorem meaning (p : Plans I I) (x k : ℕ) :
    Routes.keeps p (fun _ => x) univ s k ↔ enough p s k := by
  have agree (t : Finset I) (m r : ℕ) :
      CleanPeaches.Residue.agree (Loss.observe (fun _ => x) t) m r ↔
        (t.Nonempty → x % m = r) := by simp [Loss.reading,Finset.Nonempty]
  constructor
  · intro ok u le full
    have h := (Loss.equality ..).mp (ok u le) 1 (by decide) 1
    simpa [agree,full,Nat.mod_one] using h
  intro h u le
  apply (Loss.equality ..).mpr
  intro m _ r
  rw [agree,agree]
  exact ⟨fun a b => a (h u le b), fun a ⟨i,hi⟩ =>
    a ⟨i,Finset.mem_filter.mpr ⟨mem_univ i,(Finset.mem_filter.mp hi).2⟩⟩⟩

theorem prices {k : ℕ} (hk : 1 ≤ k) :
    (enough spread s k ↔ s = univ) ∧ (enough (pooled z) s k ↔ z ∈ s) := by
  constructor
  · constructor
    · intro ok
      apply eq_univ_of_forall
      intro i
      have someLeft : (live spread univ {i}).Nonempty := by simp [(at_one z i).1]
      obtain ⟨j,hj⟩ := ok {i} (by simpa using hk) someLeft
      obtain ⟨mem,eq⟩ := (spread_live s {i} j).mp hj
      rwa [eq i (mem_singleton_self i)]
    · rintro rfl u _ h
      exact h
  · constructor
    · intro ok
      have someLeft : (live (pooled z) univ {z}).Nonempty := by simp [(at_one z z).2]
      obtain ⟨j,hj⟩ := ok {z} (by simpa using hk) someLeft
      obtain ⟨mem,q⟩ := (pooled_live z s {z} j).mp hj
      split at q
      · subst j
        exact mem
      · simp at q
    · rintro hz u _ ⟨i,hi⟩
      have mem := pooled_first z univ u (mem_univ z) i hi
      exact ⟨z,Finset.mem_filter.mpr ⟨hz,(Finset.mem_filter.mp mem).2⟩⟩

#print axioms equal_counts
#print axioms meaning
#print axioms prices

end PrimeWorkshop.Choices
