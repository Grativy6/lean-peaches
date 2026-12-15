import Mathlib.Data.Set.Basic

/-! Local choices are independent. Keep enough of a table of responses
to recover every answer of a closure-valued receiver. -/
namespace RingLab.Independent
open Set
variable {ι ω : Type*}

structure Receiver (ι : Type*) where
  close : Set ι → Set ι
  extend : ∀ A, A ⊆ close A
  mono : ∀ {A B}, A ⊆ B → close A ⊆ close B
  twice : ∀ A, close (close A) = close A

abbrev Table (ι ω : Type*) := ι → Set ω

def active (f : Table ι ω) (s : ι → ω) : Set ι := {i | s i ∈ f i}
def always (f : Table ι ω) : Set ι := {i | ∀ w, w ∈ f i}
def save (C : Receiver ι) (f : Table ι ω) : Table ι ω :=
  fun i => {w | i ∈ C.close (always f) ∨ w ∈ f i}

variable (C : Receiver ι) (f g : Table ι ω)

theorem base (s : ι → ω) : always f ⊆ active f s :=
  fun i h => h (s i)

theorem read (s : ι → ω) :
    C.close (active (save C f) s) = C.close (active f s) := by
  apply Subset.antisymm
  · have sub : active (save C f) s ⊆ C.close (active f s) := by
      rintro i (fixed|yes)
      · exact C.mono (base f s) fixed
      · exact C.extend _ yes
    exact (C.mono sub).trans (C.twice _).le
  · exact C.mono fun _ h => Or.inr h

/-- A saved yes is precisely an item forced into the output whenever
its own assigned choice is fixed, with all other choices still free. -/
theorem recover (i : ι) (w : ω) :
    w ∈ save C f i ↔ ∀ s : ι → ω, s i = w → i ∈ C.close (active f s) := by
  classical
  constructor
  · intro h s eq
    rw [←read C f s]
    apply C.extend
    exact (show s i ∈ save C f i by rw [eq]; exact h)
  · intro forced
    by_cases yes : w ∈ f i
    · exact Or.inr yes
    left
    have avail (j : ι) : ∃ v, (j=i → v=w) ∧ (v ∈ f j → j ∈ always f) := by
      by_cases same : j=i
      · subst j
        exact ⟨w,fun _ => rfl,fun p => (yes p).elim⟩
      by_cases sure : j ∈ always f
      · exact ⟨w,fun _ => rfl,fun _ => sure⟩
      have no : ∃ v, v ∉ f j := by
        by_contra bad
        exact sure (fun v => by
          by_contra gone
          exact bad ⟨v,gone⟩)
      obtain ⟨v,hv⟩ := no
      exact ⟨v,fun h => (same h).elim,fun p => (hv p).elim⟩
    let s := fun j => Classical.choose (avail j)
    have sub : active f s ⊆ always f := fun j h => (Classical.choose_spec (avail j)).2 h
    exact C.mono sub (forced s ((Classical.choose_spec (avail i)).1 rfl))

theorem exact_table :
    save C f = save C g ↔
    ∀ s : ι → ω, C.close (active f s) = C.close (active g s) := by
  constructor
  · intro eq s
    rw [← read C f,eq,read C g]
  · intro eq
    funext i
    ext w
    simp only [recover,eq]

theorem greatest (h : ∀ s : ι → ω, C.close (active f s) = C.close (active g s))
    (i : ι) : g i ⊆ save C f i := by
  rw [(exact_table C f g).mpr h]
  exact fun _ yes => Or.inr yes

def combine (f g : Table ι ω) : Table ι ω := fun i => f i ∪ g i

theorem pooled (A B : Set ι) :
    C.close (C.close A ∪ C.close B) = C.close (A ∪ B) := by
  apply Subset.antisymm
  · have sub : C.close A ∪ C.close B ⊆ C.close (A∪B) :=
      union_subset (C.mono subset_union_left) (C.mono subset_union_right)
    exact (C.mono sub).trans (C.twice _).le
  · exact C.mono (union_subset_union (C.extend _) (C.extend _))

theorem combine_saved :
    save C (combine (save C f) (save C g)) = save C (combine f g) := by
  apply (exact_table ..).mpr
  intro s
  change C.close (active (save C f) s ∪ active (save C g) s) =
    C.close (active f s ∪ active g s)
  rw [←pooled C,read C f,read C g,pooled C]

def hits (A P : Set ι) := ∃ x ∈ A, x ∈ P

def receiver (menu : Set (Set ι)) : Receiver ι where
  close A := {i | ∀ P ∈ menu, i ∈ P → hits A P}
  extend A i ha P _ h := ⟨i,ha,h⟩
  mono := by
    intro A B sub i h P hp hi
    obtain ⟨x,hx,px⟩ := h P hp hi
    exact ⟨x,sub hx,px⟩
  twice := by
    intro A
    ext i
    constructor
    · intro h P hp hi
      obtain ⟨x,hx,px⟩ := h P hp hi
      exact hx P hp px
    · intro h P hp hi
      exact ⟨i,h,hi⟩

theorem read_hits (menu : Set (Set ι)) (A B : Set ι) :
    (receiver menu).close A = (receiver menu).close B ↔
       ∀ P ∈ menu, hits A P ↔ hits B P := by
  have transfer (X Y : Set ι) (same : (receiver menu).close X = (receiver menu).close Y)
      (P : Set ι) (hp : P ∈ menu) (yes : hits X P) : hits Y P := by
    obtain ⟨i,hx,hi⟩ := yes
    have hy := (receiver menu).extend X hx
    rw [same] at hy
    exact hy P hp hi
  constructor
  · intro h P hp
    exact ⟨transfer _ _ h P hp,transfer _ _ h.symm P hp⟩
  · intro h
    ext i
    exact ⟨fun ha P hp hi => (h P hp).mp (ha P hp hi),
           fun hb P hp hi => (h P hp).mpr (hb P hp hi)⟩

def ready (menu : Set (Set ι)) (A : Set ι) := ∀ P ∈ menu, hits A P

/-- Remove redundant supersets of tests first. Then future additions
separate exactly the same states as the individual hit tests. -/
theorem future (menu : Set (Set ι))
    (minimal : ∀ P ∈ menu, ∀ Q ∈ menu, Q ⊆ P → P=Q) (A B : Set ι) :
    (∀ X, ready menu (A∪X) ↔ ready menu (B∪X)) ↔
    (receiver menu).close A = (receiver menu).close B := by
  classical
  have isolate (S P : Set ι) (hp : P ∈ menu) : ready menu (S∪Pᶜ) ↔ hits S P := by
    constructor
    · intro h
      obtain ⟨x,hx,xp⟩ := h P hp
      exact ⟨x,hx.resolve_right (fun n => n xp),xp⟩
    · intro yes Q hq
      by_contra miss
      have inc : Q ⊆ P := by
        intro x hx
        by_contra out
        exact miss ⟨x,Or.inr out,hx⟩
      obtain rfl := minimal P hp Q hq inc
      obtain ⟨x,hx,xp⟩ := yes
      exact miss ⟨x,Or.inl hx,xp⟩
  rw [read_hits]
  constructor
  · intro eq P hp
    exact (isolate A P hp).symm.trans ((eq Pᶜ).trans (isolate B P hp))
  · intro eq X
    have both : (receiver menu).close (A∪X) = (receiver menu).close (B∪X) := by
      rw [←pooled,←pooled (receiver menu) B, (read_hits menu A B).mpr eq]
    have h := (read_hits menu (A∪X) (B∪X)).mp both
    exact ⟨fun a P hp => (h P hp).mp (a P hp),fun b P hp => (h P hp).mpr (b P hp)⟩

#print axioms base
#print axioms read
#print axioms recover
#print axioms exact_table
#print axioms greatest
#print axioms pooled
#print axioms combine_saved
#print axioms read_hits
#print axioms future
end RingLab.Independent
