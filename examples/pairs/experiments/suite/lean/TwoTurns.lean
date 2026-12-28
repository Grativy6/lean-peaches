import FirstOffer
namespace Warning
open FirstOffer

-- As in #021, histories here are stored newest first. A true answer
-- continues the episode. We charge for no state after the first rejection.
abbrev Machine := TheCostOfRemembering.Listener Nat Nat
def valid (n : Nat) (h : List Nat) := ∀ x∈h, x<n
def bounded (n m : Nat) (L : Machine) :=
  L.start<m ∧ ∀ q i, q<m → i<n → L.next q i<m
def after (L : Machine) : List Nat → Nat
  | [] => L.start
  | x::h => L.next (after L h) x
def pass (h : List Nat) (i : Nat) := i∉h ∨ h.head?=some i
def correct (n : Nat) (L : Machine) :=
  ∀ h, valid n h → allowed h → ∀ i, i<n → (L.charge (after L h) i=true ↔ pass h i)
def solves (n m : Nat) := ∃ L, bounded n m L ∧ correct n L

def same (n : Nat) (h g : List Nat) :=
  h.head?=g.head? ∧ ∀ i, i<n → (i∈h ↔ i∈g)
def two (n : Nat) (h g : List Nat) :=
  ∀ j, j<n → (pass h j ↔ pass g j) ∧
    (pass h j → ∀ i, i<n → (pass (j::h) i ↔ pass (j::g) i))

variable {n m : Nat} {L : Machine} {g h : List Nat}

theorem original (h : List Nat) (i : Nat) (ok : allowed h) :
    allowed (i::h) ↔ pass h i := ⟨fun a => a.1,fun p => ⟨p,ok⟩⟩

theorem run (L : Machine) (h : List Nat) :
    after L h = TheCostOfRemembering.after L h.reverse := by
  induction h with
  | nil => rfl
  | cons x h ih =>
    rw [after,ih]
    simp [TheCostOfRemembering.after]

theorem valid_cons {i : Nat} (hi : i<n) (v : valid n h) : valid n (i::h) := by
  intro j mem
  rcases List.mem_cons.mp mem with rfl|w
  · exact hi
  · exact v j w

theorem fits_after (fit : bounded n m L) (v : valid n h) : after L h<m := by
  induction h with
  | nil => exact fit.1
  | cons x h ih =>
    exact fit.2 _ _ (ih fun i hi => v i (List.mem_cons_of_mem _ hi)) (v x (by simp))

theorem compare (ok : correct n L) (vh : valid n h) (vg : valid n g)
    (ah : allowed h) (ag : allowed g) (eq : after L h=after L g) : two n h g := by
  intro j hj
  have first : pass h j ↔ pass g j := by
    rw [←ok h vh ah j hj,←ok g vg ag j hj,eq]
  refine ⟨first,?_⟩
  intro one i hi
  rw [←ok _ (valid_cons hj vh) ⟨one,ah⟩ i hi,
      ←ok _ (valid_cons hj vg) ⟨first.mp one,ag⟩ i hi,after,after,eq]

theorem reverseTwo (a : two n h g) : two n g h := by
  intro i hi
  obtain ⟨l,r⟩ := a i hi
  exact ⟨l.symm,fun p j hj => (r (l.mpr p) j hj).symm⟩

theorem other (hn : 2≤n) (vg : valid n g) {i : Nat} (missing : i∉g) :
    ∃ j, j<n ∧ j≠i ∧ pass g j := by
  cases g with
  | nil =>
    by_cases eq : i=0
    · exact ⟨1,hn,by omega,Or.inl (by simp)⟩
    · exact ⟨0,by omega,Ne.symm eq,Or.inl (by simp)⟩
  | cons y ys =>
    exact ⟨y,vg y (by simp),fun eq => missing (by simp [eq]),Or.inr rfl⟩

theorem seenAgain (hn : 2≤n) (vg : valid n g) (a : two n h g) (i : Nat) (hi : i<n) :
    i∈h → i∈g := by
  intro old
  apply Classical.byContradiction
  intro bad
  obtain ⟨j,hj,ne,go⟩ := other hn vg bad
  have u := (a j hj).2 ((a j hj).1.mpr go) i hi
  have p := u.mpr (Or.inl (by simp [Ne.symm ne,bad]))
  rcases p with no|e
  · exact no (List.mem_cons_of_mem _ old)
  · exact ne (Option.some.inj e)

theorem recover (hn : 2≤n) (vh : valid n h) (vg : valid n g) :
    two n h g ↔ same n h g := by
  constructor
  · intro a
    have mem : ∀ i, i<n → (i∈h ↔ i∈g) :=
      fun i hi => ⟨seenAgain hn vg a _ hi,seenAgain hn vh (reverseTwo a) _ hi⟩
    refine ⟨?_,mem⟩
    cases h with
    | nil =>
      cases g with
      | nil => rfl
      | cons x xs =>
        have := (mem x (vg _ (by simp))).mpr (by simp)
        contradiction
    | cons x xs =>
      have hx := vh x (by simp)
      have seen := (mem _ hx).mp (by simp)
      exact ((a x hx).1.mp (Or.inr rfl) |>.resolve_left (fun u => u seen)).symm
  · rintro ⟨e,mem⟩ j hj
    constructor
    · simp only [pass,e,mem j hj]
    · intro _ i hi
      simp only [pass,List.mem_cons,List.head?_cons,mem i hi]
end Warning
