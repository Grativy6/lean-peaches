import Blocks

/- Histories are stored newest first. At most n+1 observations are
   requested. No constraints are placed on longer or empty histories.
   Each address decodes one label. A repeated request must stay. -/
namespace Meter
open Blocks

structure Device (k n : Nat) where
  out : List (Fin k) → Nat
  faithful : ∀ a b (h g : List (Fin k)), h.length ≤ n → g.length ≤ n →
    out (a::h) = out (b::g) → a=b
  up : ∀ a (h : List (Fin k)), h.length ≤ n → out h ≤ out (a::h)
  still : ∀ a (h : List (Fin k)), h.length < n → out (a::a::h) = out (a::h)

variable {k n : Nat} (D : Device k n)

def final (a : Fin k) (z : Nat) :=
  ∃ h : List (Fin k), h.length = n ∧ D.out (a::h) = z

def fits (budget : Fin k → Nat) :=
  ∀ a, ∃ slots : List Nat, slots.length ≤ budget a ∧ ∀ z, final D a z → z ∈ slots

def sized (N : Nat) :=
  ∀ a z, final D a z → z < N

noncomputable def read (D : Device k n) (z : Nat) : Option (Fin k) := by
  classical
  exact if h : ∃ a, final D a z then some (Classical.choose h) else none

theorem extend (a : Fin k) {h : List (Fin k)} (len : h.length ≤ n) :
    final D a (D.out (a::h)) := by
  suffices ∀ r (g : List (Fin k)), r+g.length=n → final D a (D.out (a::g))
      from this (n-h.length) h (by omega)
  intro r
  induction r with
  | zero =>
    intro g p
    exact ⟨g,by omega,rfl⟩
  | succ r ih =>
    intro g p
    have v := ih (a::g) (by simp only [List.length_cons];omega)
    rwa [D.still a g (by omega)] at v

theorem recovers {z a} (p : final D a z) : read D z = some a := by
  have e : ∃ b, final D b z := ⟨a,p⟩
  rw [read,dite_eq_left e]
  obtain ⟨h,r,u⟩ := Classical.choose_spec e
  obtain ⟨g,w,v⟩ := p
  exact congrArg some (D.faithful _ _ _ _ (by omega) (by omega) (u.trans v.symm))

theorem read_all (a : Fin k) {h : List (Fin k)} (len : h.length ≤ n) :
    read D (D.out (a::h)) = some a := recovers D (extend D a len)

/-- Choose the largest possible immediate output at each stage.
    This is a proof witness. The device itself can depend on history. -/
noncomputable def tip (pos : 0<k) (h : List (Fin k)) :=
  Classical.choose (Counts.top pos (fun a => D.out (a::h)))

noncomputable def path (pos : 0<k) : Nat → List (Fin k)
  | 0 => []
  | t+1 => tip D pos (path pos t) :: path pos t

theorem size_path (pos : 0<k) (t : Nat) : (path D pos t).length=t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [path,List.length_cons,ih]

noncomputable def found (pos : 0<k) : Layout k n where
  site t a := D.out (a :: path D pos t)
  edge t := tip D pos (path D pos t)
  unique t p a b e := D.faithful a b _ _ (by rwa [size_path]) (by rwa [size_path]) e
  top t _ a := Classical.choose_spec (Counts.top pos (fun i => D.out (i::path D pos t))) a
  bottom t p b := by
    have m := D.up b (path D pos (t+1)) (by rw [size_path];omega)
    rw [path] at m ⊢
    exact m
  contact t p := by
    rw [path]
    exact D.still _ _ (by rwa [size_path])

theorem forced (pos : 0<k) (a : Fin k) {z} (h : z ∈ places (found D pos) a n) :
    final D a z := by
  obtain ⟨t,p,e⟩ := (contains _ _ (Nat.le_refl n) _).mp h
  rw [← e]
  exact extend D a (h:=path D pos t) (by rwa [size_path])

theorem need {budget : Fin k → Nat} (pos : 0<k) (grant : fits D budget) (a : Fin k) :
    n+1 ≤ budget a + Turns.uses (found D pos).edge n a := by
  obtain ⟨slots,room,h⟩ := grant a
  have sub : places (found D pos) a n ⊆ slots := fun z p => h z (forced D pos a p)
  have q := (no_duplicates _ _ (Nat.le_refl n)).length_le_of_subset sub
  have e := count (found D pos) a n
  omega

end Meter
