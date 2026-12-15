import TwoMore
import Separate

/-! The Porch's change of two callers, with silence visible on both
scheduled turns. This board uses the smaller limit of 108. -/
namespace PrimeWorkshop.TwoVisits
open Triangle ReturnPath

def pool := (List.range 109).filter allowed

def more (later : Bool) : List ℕ := if later then [8,43] else [2,30]

/-- None means observed silence. True asks about Seven, false about
membership in the Porch's Green set. -/
def request (later : Bool) (r : Reading) : Option Bool :=
  if (more later ++ calls).any (fun t => raw t == r) then
    some (r == raw 50 || r == raw 61)
  else none

def reply (q : Option Bool) (g : Answer) : Option Bool :=
  match q with
  | none => none
  | some true => some g.1
  | some false => some ([(true,true,true),(false,true,false),(false,false,false)].contains g)

def packet (later : Bool) (d : ℕ) := request later (raw d)

def isolated {T : Type} [BEq T] (read : ℕ → T) :=
  pool.filter fun d => !(pool.any fun b => b != d && read b == read d)

def firstView (d : ℕ) := (answer d,packet false d)
def lastView (d : ℕ) := (answer d,packet true d)
def both (d : ℕ) := (answer d,packet false d,packet true d)

set_option maxHeartbeats 8000000 in
theorem working : ∀ l : Bool, Works 108 (fun d => reply (packet l d) (answer d)) := by
  intro l
  cases l <;> apply checked <;> decide +kernel

set_option maxHeartbeats 8000000 in
theorem visits : pool.length = 80 ∧ isolated firstView = [] ∧ isolated lastView = [] ∧
    isolated both = [2,8,29,30,39,43] := by decide +kernel

theorem at29 :
    pool.filter (fun b => firstView b == firstView 29) = [2,29] ∧
    pool.filter (fun b => lastView b == lastView 29) = [8,29] := by decide +kernel

/-- Same sign, first request and second request as 29 in both rounds.
Without the common-source premise, the current source can be 8. -/
theorem different :
    2 ∈ pool ∧ 8 ∈ pool ∧ 29 ∈ pool ∧ firstView 2 = firstView 29 ∧
      lastView 8 = lastView 29 ∧ (8:ℕ) ≠ 29 := by decide +kernel

#print axioms working
#print axioms visits
#print axioms at29
#print axioms different
end PrimeWorkshop.TwoVisits
