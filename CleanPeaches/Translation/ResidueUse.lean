module
public import CleanPeaches.Translation.ResidueMinimum
import Mathlib.Tactic

/-! Preserve every depth of the prime-power tests for a whole trip.
The unrestricted comparison ranges over all allowed single destinations,
including the ones where two proposed packets might disagree. -/
@[expose] public section
namespace CleanPeaches.Residue
open Continuation

variable {P : Type*} (d : Travel P)

def finish (xs : List (Cell P)) (b : ℕ) :=
  collect ((xs.filter fun x => decide (x.paid ≤ b)).map Row.label)

theorem finish_test (xs : List (Cell P)) (b : ℕ) (z : Test) :
    passes (finish xs b) z ↔ ∀ x ∈ xs, x.paid ≤ b → passes x.label z := by
  simp [finish,passes_collect]
  grind

theorem stopping {xs ys : List (Cell P)} (h : Matches d xs ys) (b : ℕ) :
    finish xs b = finish ys b := by
  have go {a c : List (Cell P)} (eq : Matches d a c) (z : Test)
      (w : passes (finish a b) z) : passes (finish c b) z := by
    apply (finish_test ..).mpr
    intro x hx le
    have testAt : passes (read d a (point x)) z := by
      apply (test ..).mpr
      exact fun y hy ok => (finish_test ..).mp w _ hy
        (le_trans (Nat.le_add_right y.paid _) (le_trans ok le))
    rw [eq] at testAt
    exact (test ..).mp testAt _ hx (self d x)
  exact (ext ..).mpr fun z => ⟨go h z,go (fun q => (h q).symm) z⟩

/-- No choice of a later query or of a shared continuation is necessary
at packing time. All prime powers suffice for the reverse implication. -/
theorem future_iff (xs ys : List (Cell P)) :
    Matches d xs ys ↔ ∀ stages : List (List (Tail P)), ∀ b,
      SamePowers (finish (continueWith d xs stages) b)
                 (finish (continueWith d ys stages) b) := by
  constructor
  · exact fun good s b => (complete ..).mpr (stopping d (future d good s) b)
  intro all u
  let stage : List (List (Tail P)) := [[⟨u.1,u.1,0⟩]]
  have one (l : List (Cell P)) :
      finish (continueWith d l stage) u.2 = read d l u := by
    apply (ext ..).mpr
    intro z
    simp only [finish_test,test,continueWith,stage,List.foldl_cons,List.foldl_nil,join]
    simp [List.mem_flatMap,hits,extend]
    grind
  rw [←one xs,←one ys]
  exact (complete ..).mp (all stage u.2)

/-- The raw inputs name actual natural-number answers. A calculated
residue class in a packet need not itself be one of those answers. -/
def liftRow (x : Row P ℕ) : Cell P := ⟨x.stop,x.paid,put x.label⟩

theorem source (xs : List (Row P ℕ)) (b : ℕ) :
    finish (xs.map liftRow) b =
      summarize ((xs.filter fun r => decide (r.paid ≤ b)).map Row.label) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x.paid ≤ b
    · simp [finish,collect,liftRow,summarize,h] at ih ⊢
      exact congrArg (merge (put x.label)) ih
    · simpa [finish,liftRow,h] using ih

theorem pack_future [DecidableEq P] (xs : List (Cell P)) (stages : List (List (Tail P)))
    (b : ℕ) : finish (continueWith d (compact d xs) stages) b =
      finish (continueWith d xs stages) b :=
  (stopping d (future d (compact_ok d xs) stages) b).symm

theorem minimum [DecidableEq P] (sep : ∀ i j, d.step i j = 0 → i = j)
    (xs ys : List (Cell P))
    (agreeOn : ∀ stages : List (List (Tail P)), ∀ b,
      SamePowers (finish (continueWith d xs stages) b)
                 (finish (continueWith d ys stages) b)) :
    (compact d xs).length ≤ ys.length :=
  minimal d xs sep ((future_iff ..).mpr agreeOn)

end CleanPeaches.Residue
