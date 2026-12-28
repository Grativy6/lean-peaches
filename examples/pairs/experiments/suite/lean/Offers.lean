import Reach
namespace Trust
open Warning Clock

-- Only a legal next offer after a legal history is constrained.
-- Charge means this ID has never occurred before.
def correct (n : Nat) (rank : Bool) (L : Machine) :=
  ∀ h, valid n h → lawful rank 2 h → ∀ i, i<n → 0<Clock.run rank 2 h i →
    (L.charge (after L h) i=true ↔ i∉h)
def serves (n m : Nat) (rank : Bool) :=
  ∃ L, bounded n m L ∧ correct n rank L

def live (r : Bool) (h : List Nat) (i : Nat) := 0 < Clock.run r 2 h i
def mark (L : Machine) (q x : Nat) := if L.charge q x then 0 else 1
def matchList (n : Nat) (L : Machine) (q : Nat) (h : List Nat) :=
  ∀ x, x<n → (mark L q x=1 ↔ x∈h)
def starts (L : Machine) (x y : Nat) := after L [y,x]
def joined (L : Machine) (x y : Nat) := starts L x y=starts L y x
def led (n : Nat) (r : Bool) (L : Machine) (q x : Nat) :=
  ∃ h, valid n h ∧ lawful r 2 h ∧ h.head?=some x ∧ after L h=q ∧ ∀ u∈h, mark L q u=1

variable {n q x y z : Nat} {L : Machine} {r : Bool} {h : List Nat}
theorem binary (L : Machine) (q i : Nat) : mark L q i≤1 := by
  unfold mark;split <;> decide

theorem never (r : Bool) (h : List Nat) (x : Nat) : Clock.run r 2 h x=3 ↔ x∉h := by
  have cap : ∀ v, fit (x+1) 2 (Clock.run r 2 v) := by
    intro v
    induction v with
    | nil => exact fun _ _ => Nat.le_refl _
    | cons i v ih => exact step_fit ih _
  induction h with
  | nil => simp [Clock.run,init]
  | cons i h ih =>
    have f := cap h x (by omega)
    by_cases e : x=i
    · subst x;simp [Clock.run,Clock.step]
    simp only [Clock.run,Clock.step,e,↓reduceIte,List.mem_cons,false_or,fade,show 2+1=3 by rfl]
    refine Iff.trans ?_ ih
    split <;> first | omega | split <;> omega

theorem allowedNew (r : Bool) {h : List Nat} {x : Nat} (fresh : x∉h) : live r h x := by
  unfold live
  rw [(never _ _ _).mpr fresh];decide
theorem newest (r : Bool) (x : Nat) (h : List Nat) : live r (x::h) x := by
  simp [live,Clock.run,Clock.step]
theorem penultimate (r : Bool) (x y : Nat) (h : List Nat) : live r (y::x::h) x := by
  by_cases eq : x=y
  · subst y;exact newest _ _ _
  · simp [live,Clock.run,Clock.step,eq,fade]
    repeat first | decide | split

theorem canTell (ok : correct n r L) (v : valid n h) (g : lawful r 2 h)
    (hx : x<n) (go : live r h x) : mark L (after L h) x=1 ↔ x∈h := by
  have a := ok _ v g x hx go
  unfold mark
  by_cases fresh : x∉h
  · simp [a,fresh]
  · simp at fresh
    simp [a,fresh]

theorem present (ok : correct n r L) (v : valid n h) (g : lawful r 2 h)
    (hx : x<n) (yes : mark L (after L h) x=1) : x∈h := by
  apply Classical.byContradiction
  intro fresh
  exact fresh ((canTell ok v g hx (allowedNew _ fresh)).mp yes)

theorem head_valid (hx : x<n) : valid n [x] := by simp [valid,hx]
theorem head_safe (r : Bool) (x : Nat) : lawful r 2 [x] :=
  ⟨trivial,allowedNew _ (by simp)⟩
theorem pair_safe (r : Bool) (x y : Nat) : lawful r 2 [y,x] := by
  refine ⟨head_safe _ _,?_⟩
  by_cases eq : y=x
  · subst y;exact newest _ _ _
  · exact allowedNew _ (by simp [eq])

theorem startView (ok : correct n r L) : matchList n L L.start [] := by
  intro i hi
  exact canTell (h:=[]) ok (by simp [valid]) trivial hi (allowedNew _ (by simp))
theorem singleView (ok : correct n r L) (hx : x<n) : matchList n L (after L [x]) [x] := by
  intro i hi
  apply canTell ok (head_valid hx) (head_safe r x) hi
  by_cases e : i=x
  · subst i;exact newest _ _ _
  · exact allowedNew _ (by simp [e])
theorem pairView (ok : correct n r L) (hx : x<n) (hy : y<n) :
    matchList n L (starts L x y) [y,x] := by
  intro i hi
  apply canTell ok (valid_cons hy (head_valid hx)) (pair_safe _ _ _) hi
  by_cases e : i=y
  · subst i;exact newest _ _ _
  by_cases f : i=x
  · subst i;exact penultimate _ _ _ _
  exact allowedNew _ (by simp [e,f])

-- If two histories end on different names at one state, appending a fresh
-- ID makes the two earlier names both possible legal repeats.
theorem push (ok : correct n r L) (v : valid n h) (g : lawful r 2 h)
    (hz : z<n) (go : live r h z) (last : h.head?=some x) :
    mark L (L.next (after L h) z) x=1 := by
  cases h with
  | nil => contradiction
  | cons y t =>
    have eq : y=x := Option.some.inj last
    subst x
    exact (canTell ok (valid_cons hz v) ⟨g,go⟩ (v _ (by simp))
      (penultimate _ _ _ _)).mpr (by simp)

theorem triple (ok : correct n r L) (hx : x<n) (hy : y<n) (hz : z<n)
    (zx : z≠x) (zy : z≠y) (mer : joined L x y) :
    matchList n L (L.next (starts L x y) z) [z,y,x] := by
  have u : live r [y,x] z := allowedNew _ (by simp [zx,zy])
  have w : live r [x,y] z := allowedNew _ (by simp [zx,zy])
  have v := valid_cons hz (valid_cons hy (head_valid hx))
  have g : lawful r 2 [z,y,x] := ⟨pair_safe _ _ _,u⟩
  intro i hi
  constructor
  · exact present ok v g hi
  · intro mem
    simp at mem
    rcases mem with e|e|e
    · subst i
      exact (canTell ok v g hz (newest _ _ _)).mpr (by simp)
    · subst i
      exact push ok (valid_cons hy (head_valid hx)) (pair_safe _ _ _) hz u rfl
    · subst i
      rw [show starts L x y=starts L y x from mer]
      exact push ok (valid_cons hx (head_valid hy)) (pair_safe _ _ _) hz w rfl

end Trust
