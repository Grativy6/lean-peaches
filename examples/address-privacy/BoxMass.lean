import Spare

/- Side-information price after grouping both clock values into
   adjacent pairs. The groups are names for equal physical addresses,
   as established by Binning.pair. -/
namespace BoxMass
open Binning Pascal Weights
variable {k : Nat}

theorem add (n : Nat) (f g : List (Fin k) → Nat) :
    tally n (fun x => f x + g x) = tally n f + tally n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [tally,tally,tally,← Counts.plus]
    apply congrArg Counts.total
    funext x
    exact ih (fun h => f (x::h)) (fun h => g (x::h))

def view (a : Fin k) (g : Nat) (h : List (Fin k)) :=
  (bin g (Arrival.since a h),bin g (Events.changes a h))

/-- 17 is an unreachable index used to pad the bins at the ends. -/
def base (g i : Nat) := 2*i-g
def upper (g i : Nat) := if 2*i < g then 17 else 2*i-g+1

def indicator (r f i j : Nat) := if r=i ∧ f=j then 1 else 0

theorem split (r f g i j : Nat) (pr : r≤16) (pf : f≤16) (p : g≤1) :
    (if bin g r=i ∧ bin g f=j then 1 else 0) =
    (indicator r f (base g i) (base g j) + indicator r f (base g i) (upper g j)) +
    (indicator r f (upper g i) (base g j) + indicator r f (upper g i) (upper g j)) := by
  have one : ∀ x y, x≤16 → (bin g x=y ↔ x=base g y ∨ x=upper g y) ∧
      ¬ (x=base g y ∧ x=upper g y) := by
    intro x y l
    unfold base bin upper
    split <;> omega
  obtain ⟨a,b⟩ := one r i pr
  obtain ⟨c,d⟩ := one f j pf
  simp only [a,c]
  unfold indicator
  split <;> split <;> split <;> split <;> split <;> omega

def cell (k r f : Nat) : Nat :=
  if r≤16 then
    match r,f with
    | 0,0 => 1
    | 0,_+1 => 0
    | _+1,0 => 0
    | x+1,y+1 => choose x y * (k-1)^(y+1)
  else 0

theorem weight (a : Fin k) (r f : Nat) : atPoint a 16 r f = cell k r f := by
  by_cases good : r≤16
  · rw [cell.eq_def,ite_eq_left good]
    cases r with
    | zero =>
      cases f with
      | zero => exact quiet a 16
      | succ f => exact impossible a (by unfold ClockPair.legal;omega)
    | succ r =>
      cases f with
      | zero => exact impossible a (by unfold ClockPair.legal;omega)
      | succ f => exact formula a good f
  rw [cell.eq_def,ite_eq_right good,impossible a (by unfold ClockPair.legal;omega)]

def sum4 (k g i j : Nat) :=
  (cell k (base g i) (base g j) + cell k (base g i) (upper g j)) +
  (cell k (upper g i) (base g j) + cell k (upper g i) (upper g j))

theorem aggregate (a : Fin k) {g} (p : g≤1) (i j : Nat) :
    (Catalog.entries 16 (view a g) (i,j)).length = sum4 k g i j := by
  rw [Catalog.entries,Catalog.mass,sum4,← weight a,← weight a,← weight a,← weight a]
  unfold atPoint
  rw [← add,← add,← add]
  apply Pascal.ext
  intro w l
  have u := Arrival.index a w
  have v := Events.bounded a w
  simp only [view,decide_eq_true_eq,Prod.mk.injEq]
  exact split _ _ _ i j (by omega) (by omega) p

end BoxMass
