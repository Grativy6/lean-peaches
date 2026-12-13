/-! Plain Lean 4. The target starts at
231413 + 4478976 * (s + 729*k).
The time limit is seven ordinary target ticks. An allowance is
a number of extra odd moves available to the smaller visitor. -/
namespace PriceCard

def casesLeft : List Nat :=
  [61,88,223,304,331,361,385,412,466,547,574,628,655,709]

inductive Result where
  | thirteen
  | fourteen
  | later
deriving DecidableEq, Repr

open Result

def result (s k : Nat) : Result :=
  if s=361 then if k%3=2 then fourteen else thirteen
  else if s=223 then if k%3=2 then thirteen else if k%9=0 then fourteen else later
  else if (s=331 ∧ k%9=4) ∨ (s=385 ∧ k%9=1) ∨ (s=709 ∧ k%9 ∈ [1,3,5]) then fourteen
  else later

def fits (b : Nat) : Result → Bool
  | thirteen => decide (13 ≤ b)
  | fourteen => decide (14 ≤ b)
  | later => false

/-- m is 1, 3 or 9, according to how many digits survived. -/
def answers (s m r : Nat) :=
  (((List.range 9).filter (fun k => k%m == r)).map (result s)).eraseDups

def describe : Result → String
  | thirteen => "13"
  | fourteen => "14"
  | later => "above 14 or no visit by seven"

def verdict (b : Nat) (xs : List Result) :=
  if xs.isEmpty then "invalid reading"
  else if xs.all (fits b) then "yes"
  else if xs.any (fits b) then "open"
  else "no"

def showCard (s m r : Nat) : IO Unit := do
  let xs := answers s m r
  IO.println s!"Index {s}   |   k mod {m} = {r}"
  IO.println s!"  Fits 13? {verdict 13 xs}   |   Fits 14? {verdict 14 xs}"
  IO.println ("  Minimum extra odd moves   " ++ String.intercalate " / " (xs.map describe))

def demo : IO Unit := do
  IO.println "Seven target ticks. All fourteen indices missed at 12."
  for (s,m,r) in [(361,1,0),(361,3,2),(223,1,0),(223,3,0),(223,9,0),(61,1,0)] do
    showCard s m r

end PriceCard

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    PriceCard.demo
    return 0
  if let [a,b,c] := args then
    if let (some s,some m,some r) := (a.toNat?,b.toNat?,c.toNat?) then
      if s ∈ PriceCard.casesLeft ∧ m ∈ [1,3,9] ∧ r<m then
        PriceCard.showCard s m r
        return 0
  IO.eprintln "Supply one of the fourteen indices, a modulus (1, 3 or 9), and a smaller remainder."
  return 2
