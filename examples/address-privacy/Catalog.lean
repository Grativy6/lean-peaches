import Weights

/- A finite side alphabet. A public report is free to the recipient.
   One extra private index must restore the complete earlier word.
   Number each report's preimages separately. -/
namespace Catalog
variable {k n m : Nat}

def words (k : Nat) : Nat → List (List (Fin k))
  | 0 => [[]]
  | n+1 => (List.finRange k).flatMap fun a => (words k n).map (List.cons a)

theorem member (h : List (Fin k)) (n : Nat) :
    h ∈ words k n ↔ h.length=n := by
  induction n generalizing h with
  | zero => simp [words]
  | succ n ih =>
    cases h with
    | nil => simp [words]
    | cons a l =>
      constructor
      · intro g
        rw [words] at g
        obtain ⟨b,_,e⟩ := List.mem_flatMap.mp g
        obtain ⟨t,v,eq⟩ := List.mem_map.mp e
        cases eq
        rw [List.length_cons,(ih _).mp v]
      · intro v
        rw [words]
        exact List.mem_flatMap.mpr ⟨a,List.mem_finRange _,
          List.mem_map.mpr ⟨l,(ih _).mpr (by simpa using v),rfl⟩⟩

theorem unique (k n : Nat) : (words k n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words,List.Nodup,List.pairwise_flatMap]
    constructor
    · intro a _
      exact List.pairwise_map.mpr (List.Pairwise.imp
        (fun h e => h (List.cons.inj e).2) ih)
    apply List.Pairwise.imp _ (List.nodup_finRange k)
    intro a b h x p y q e
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp p
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp q
    exact h (List.cons.inj e).1

theorem mass (n : Nat) (p : List (Fin k) → Bool) :
    ((words k n).filter p).length =
    Pascal.tally n (fun h => if p h then 1 else 0) := by
  induction n generalizing p with
  | zero =>
    by_cases e : p [] = true <;> simp [words,Pascal.tally,e]
  | succ n ih =>
    rw [words,List.filter_flatMap,List.length_flatMap,Pascal.tally,Counts.total]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    rw [List.filter_map,List.length_map]
    exact ih _

variable {α : Type} [DecidableEq α]

def entries (n : Nat) (read : List (Fin k) → α) (z : α) :=
  (words k n).filter (fun h => decide (read h=z))

theorem row {w : List (Fin k)} {read : List (Fin k) → α} {z} :
    w ∈ entries n read z ↔ w.length=n ∧ read w=z := by
  simp only [entries,List.mem_filter,member,decide_eq_true_eq]

/-- A message outside the requested length has no indexing obligation. -/
def lossless (n m : Nat) (view : List (Fin k) → α) :=
  ∃ index : List (Fin k) → Nat, ∃ recover : α → Nat → List (Fin k),
    ∀ w, w.length=n → index w<m ∧ recover (view w) (index w)=w

omit [DecidableEq α] in
theorem count_lower {β : Type} (xs : List β) (f : β → Nat)
    (nd : xs.Nodup) (fits : ∀ x ∈ xs, f x<m)
    (inj : ∀ x ∈ xs, ∀ y ∈ xs, f x=f y → x=y) : xs.length ≤ m := by
  have one : (xs.map f).Nodup := by
    rw [List.Nodup,List.pairwise_map,List.pairwise_iff_getElem]
    intro i j u v lt e
    have q := inj _ (List.getElem_mem u) _ (List.getElem_mem v) e
    exact List.pairwise_iff_getElem.mp nd i j u v lt q
  have sub : xs.map f ⊆ List.range m := by
    intro z h
    obtain ⟨x,g,rfl⟩ := List.mem_map.mp h
    exact List.mem_range.mpr (fits x g)
  simpa using one.length_le_of_subset sub

theorem exact_size (n m : Nat) (view : List (Fin k) → α) :
    lossless n m view ↔ ∀ z, (entries n view z).length ≤ m := by
  constructor
  · rintro ⟨i,r,h⟩ z
    apply count_lower _ i
    · exact List.Pairwise.filter _ (unique k n)
    · intro x l
      exact (h x (row.mp l).1).1
    intro x l y p e
    obtain ⟨a,b⟩ := row.mp l
    obtain ⟨c,d⟩ := row.mp p
    have u := (h x a).2
    have v := (h y c).2
    rw [b,e] at u
    rw [d] at v
    exact u.symm.trans v
  intro h
  refine ⟨fun w => (entries n view (view w)).idxOf w,
    fun z i => ((entries n view z)[i]?).getD [],?_⟩
  intro w l
  have inRow : w ∈ entries n view (view w) := row.mpr ⟨l,rfl⟩
  have lt := List.idxOf_lt_length_iff.mpr inRow
  refine ⟨Nat.lt_of_lt_of_le lt (h _),?_⟩
  dsimp only
  rw [List.getElem?_eq_getElem lt,List.getElem_idxOf lt]
  rfl

end Catalog
