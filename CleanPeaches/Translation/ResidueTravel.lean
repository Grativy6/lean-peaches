module
public import CleanPeaches.Translation.Residue
public import CleanPeaches.Translation.Continuation
import Mathlib.Tactic

/-! Test a summary for every later remainder question. A price at a stop
may carry a calculated residue record instead of a single original answer. -/
@[expose] public section
namespace CleanPeaches.Residue
open Continuation

/-- The empty test asks whether no source was available. A pair asks
whether every supplied source has the proposed remainder. -/
abbrev Test := Option (ℕ × ℕ)

def passes (s : Record) : Test → Prop
  | none => s = none
  | some (m,a) => agree s m a

theorem ext (s t : Record) : s = t ↔ ∀ z, passes s z ↔ passes t z := by
  constructor
  · rintro rfl z; rfl
  intro h
  refine (complete ..).mp ⟨h none,?_⟩
  intro p _ k _ r
  have same : s = none ↔ t = none := h none
  have info : agree s (p^k) r ↔ agree t (p^k) r := h (some (p^k,r))
  simp only [forces,ne_eq,same,info]

theorem passes_merge (s t : Record) (z : Test) :
    passes (merge s t) z ↔ passes s z ∧ passes t z := by
  rcases z with _|⟨m,r⟩
  · exact empty s t
  · exact agreement s t m r

def collect (l : List Record) := l.foldr merge none

theorem passes_collect (l : List Record) (z : Test) :
    passes (collect l) z ↔ ∀ s ∈ l, passes s z := by
  induction l with
  | nil => rcases z with _|⟨m,r⟩ <;> simp [passes,agree,collect]
  | cons x xs ih =>
    change passes (merge x (collect xs)) _ ↔ _
    simp [passes_merge,ih]

theorem raw (l : List ℕ) : collect (l.map put) = summarize l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change merge (put x) (collect (xs.map put)) = merge (put x) (summarize xs)
    rw [ih]

variable {P : Type*} (d : Travel P)
abbrev Cell (P : Type*) := Row P Record
abbrev Point (P : Type*) := P × ℕ

def point (x : Cell P) : Point P := (x.stop,x.paid)
def hits (x : Cell P) (atPoint : Point P) : Prop :=
  charge d atPoint.1 x ≤ atPoint.2

def read (xs : List (Cell P)) (u : Point P) : Record :=
  collect ((xs.filter fun x => decide (charge d u.1 x ≤ u.2)).map Row.label)

theorem test (xs : List (Cell P)) (u : Point P) (z : Test) :
    passes (read d xs u) z ↔ ∀ x ∈ xs, hits d x u → passes x.label z := by
  simp [read,passes_collect,hits]
  grind

def Matches (xs ys : List (Cell P)) := ∀ u, read d xs u = read d ys u

theorem self (x : Cell P) : hits d x (point x) := by
  simp [hits,point,charge,d.stay]

theorem move {x y : Cell P} {u : Point P} (a : hits d y (point x)) (b : hits d x u) :
    hits d y u := (reach d (x:=x) (y:=y) a u.1).trans b

/-- The predicate on the right is a local test at the original fee
and endpoint of each input. It uses no bound on the next destination. -/
theorem local_rule (xs ys : List (Cell P)) :
    (∀ u z, passes (read d ys u) z → passes (read d xs u) z) ↔
    ∀ x ∈ xs, ∀ z, passes (read d ys (point x)) z → passes x.label z := by
  constructor
  · intro h x hx z k
    exact (test ..).mp (h _ _ k) _ hx (self d x)
  intro h u z k
  apply (test ..).mpr
  intro x hx hit
  apply h x hx z
  exact (test ..).mpr fun y hy hxy => (test ..).mp k y hy (move d hxy hit)

/-- Equal records remain equal after any common list of permitted
continuations, including a later choice of the remainder modulus. -/
theorem step {xs ys : List (Cell P)} (eq : Matches d xs ys) (ts : List (Tail P)) :
    Matches d (join d xs ts) (join d ys ts) := by
  have go {a b : List (Cell P)} (h : Matches d a b) (u : Point P) (z : Test)
      (w : passes (read d (join d b ts) u) z) :
      passes (read d (join d a ts) u) z := by
    apply (test ..).mpr
    intro r hr hit
    obtain ⟨x,hx,k⟩ := List.mem_flatMap.mp hr
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp k
    change passes x.label z
    refine (test d a (t.entry,charge d t.entry x) z).mp ?_ _ hx (le_refl _)
    rw [h]
    apply (test ..).mpr
    intro y hy can
    have c : charge d t.entry y ≤ charge d t.entry x := can
    have hcost : charge d u.1 (extend d y t) ≤ charge d u.1 (extend d x t) :=
      Nat.add_le_add_right (Nat.add_le_add_right c t.extra) _
    exact (test ..).mp w (extend d y t)
      (List.mem_flatMap.mpr ⟨y,hy,List.mem_map.mpr ⟨t,ht,rfl⟩⟩) (hcost.trans hit)
  intro u
  exact (ext ..).mpr fun z => ⟨go (fun v => (eq v).symm) u z,go eq u z⟩

theorem future {xs ys : List (Cell P)} (eq : Matches d xs ys) (stages : List (List (Tail P))) :
    Matches d (continueWith d xs stages) (continueWith d ys stages) := by
  induction stages generalizing xs ys with
  | nil => exact eq
  | cons ts rest ih => exact ih (step d eq ts)

theorem union {xs ys ws vs : List (Cell P)}
    (left : Matches d xs ys) (right : Matches d ws vs) :
    Matches d (xs ++ ws) (ys ++ vs) := by
  have app (a b : List (Cell P)) (u : Point P) (z : Test) :
      passes (read d (a ++ b) u) z ↔ passes (read d a u) z ∧ passes (read d b u) z := by
    simp only [test,List.forall_mem_append]
  intro u
  apply (ext ..).mpr
  intro z
  rw [app,app,left,right]

end CleanPeaches.Residue
