import TwoVisits
import CleanPeaches.Translation.FirstDifferent

/-! Same observed signs at both visits, possibly different parameters.
A pair is ordered. Its cost is the absolute change in the parameter. -/
namespace PrimeWorkshop.Change
open CleanPeaches.FirstDifferent Triangle TwoVisits

abbrev Reading := Answer × Option Bool × Option Bool
abbrev Path := ℕ × ℕ

def paths (o : Reading) : List Path :=
  let left := pool.filter fun i => firstView i == (o.1,o.2.1)
  let right := pool.filter fun j => lastView j == (o.1,o.2.2)
  left.product right

def change (p : Path) : ℕ := p.1 - p.2 + (p.2 - p.1)

def last (o : Reading) := keep change Prod.snd (paths o)
def start (o : Reading) := keep change Prod.fst (paths o)

theorem fits (o : Reading) (i j : ℕ) :
    (i,j) ∈ paths o ↔ i ∈ pool ∧ j ∈ pool ∧ answer i = o.1 ∧ answer j = o.1 ∧
      packet false i = o.2.1 ∧ packet true j = o.2.2 := by
  simp [paths,firstView,lastView]
  tauto

theorem close (i j b : ℕ) :
    change (i,j) ≤ b ↔ i ≤ j+b ∧ j ≤ i+b := by
  simp only [change]
  omega

def plusMinusMinus : Answer := (true,false,false)
def green := some false
def seven := some true

/-- The first changed path can preserve the current parameter. -/
theorem at30 :
    last (both 30) = [(30,30),(39,74)] ∧
    start (both 30) = [(30,30),(39,30)] := by decide +kernel

theorem atTwentyNine :
    last (both 29) = [(29,29),(2,8)] ∧
    start (both 29) = [(29,29),(2,8)] := by decide +kernel

/-- At a new observation, the earlier and current cutoffs need not agree. -/
theorem long :
    last (plusMinusMinus,green,seven) = [(29,50),(29,72)] ∧
    start (plusMinusMinus,green,seven) = [(29,50),(2,50)] := by decide +kernel

theorem allSix :
    last (both 2) = [(2,2),(29,32)] ∧
    last (both 8) = [(8,8),(32,29)] ∧
    last (both 39) = [(39,39),(39,43)] ∧
    last (both 43) = [(43,43),(43,39)] := by decide +kernel

end PrimeWorkshop.Change
