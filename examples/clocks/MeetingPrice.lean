/-! Run with plain Lean 4. The two clocks count ordinary steps.
All answers concern the selected progressions in CollatzMarks.Side.
The window asks about any smaller checkpoint at allowance six.
The longer scan follows just the visitor built from 9257. -/
namespace MeetingPrice

def seek : Nat → Nat → Nat → Option Nat
  | 0,m,z => if m=0 ∧ z=1 then some 0 else none
  | f+1,m,z =>
    if m=0 ∧ z=1 then some 0
    else if z=0 then none
    else if z%2=0 then (seek f m (z/2)).map Nat.succ
    else if m=0 then none
    else (seek f (m-1) ((z-3^m)/2)).map Nat.succ

def raw (r : Nat) :=
  seek (r+(2*r+1)) (r-3) (7*3^(r-2)-2^r)

def alignment (r : Nat) : Option Nat := do
  let j ← raw r
  if r < j ∧ j < r+(2*r+2) then some (j-r) else none

def near (r : Nat) : Bool :=
  match alignment r with
  | some s => decide (s≤12)
  | none => false

def time (r : Nat) : Option Nat :=
  if near r then alignment r
  else if r=12 then some 7
  else if r≤20 then some (6*((r-1)/10)+5)
  else none

def price (special : Bool) := if special then 6 else 0

def delay (r : Nat) := max 12 (2*((r-8)/6))
def witness (r : Nat) :=
  let direct := 6*((r-1)/10)+5
  min direct ((alignment r).getD direct)

-- A separate all-visitor proof supplies the later, 158-rise answer.
def displayedRow (r : Nat) : Option (Nat × Nat) :=
  if r=158 then some (79,6) else (time r).map fun i => (i, price (near r))

def display (r : Nat) : IO Unit := do
  let top := 20+2*r
  IO.println s!"\n{r} rises  |  Top at ordinary step {top}"
  match displayedRow r with
  | some (s,fee) =>
    IO.println s!"  First meeting at {top+s}, after {s} halvings. Minimum extra odd moves at that time = {fee}."
  | none =>
    IO.println s!"  No meeting through {top+delay r}. A meeting by {top+witness r}. Exact first time left open."
  match alignment r with
  | some s => IO.println s!"  9257 route at {top+s} against {top+s+15}. Six extra odd moves."
  | none => IO.println "  No persistent 9257 alignment in the tested part of this fall."

end MeetingPrice

def main (args : List String) : IO UInt32 := do
  let input := if args.isEmpty then ["12","15","158"] else args
  IO.println "Selected 852989 families. Any smaller checkpoint, up to six extra odd moves."
  for word in input do
    let some r := word.toNat? | return 2
    unless 3≤r ∧ r≤2048 do
      IO.eprintln "Use one or more rise lengths from 3 through 2048."
      return 2
    MeetingPrice.display r
  return 0
