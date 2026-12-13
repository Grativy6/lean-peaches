/-! One moving bit. Supply t for n = 231413 + 4478976*t.
Plain Lean 4. The companion proof establishes the formulas and
characterizes exactly which modular readings settle the choice. -/
namespace SwitchFork

def origin (t : Nat) := 231413 + 4478976*t
def seed (t : Nat) := 113 + 2187*t

def split (x : Nat) : Nat × Nat :=
  if x=0 ∨ x%2=1 then (0,x)
  else
    let p := split (x/2)
    (p.1+1,p.2)
termination_by x
decreasing_by omega

def rank (t : Nat) := 6 + (split (seed t)).1
def bit (n r : Nat) := n / 2^(r+6) % 2
def upper (n r : Nat) := decide (bit n r = r%2)

def route (n r : Nat) (high : Bool) : Nat × Nat × Nat :=
  if high then ((n+5)/2,2*r+8,2*r+7) else ((n-13)/8,2*r+7,2*r+4)

def walk (x : Nat) : Nat → Nat × Nat
  | 0 => (x,0)
  | i+1 =>
    let (y,count) := walk x i
    if y%2=0 then (y/2,count) else (3*y+1,count+1)

def check (n r : Nat) (high : Bool) : Bool :=
  let (p,i,j) := route n r high
  p < n && p%12 == 5 && walk n i == walk p j

def showVisit (t : Nat) : IO Unit := do
  let n := origin t
  let r := rank t
  let high := upper n r
  let (p,i,j) := route n r high
  let (meeting,cost) := walk n i
  unless check n r high && !(check n r (!high)) do
    throw (IO.userError "Clock replay disagrees with the selected visit")
  IO.println s!"t = {t}   start = {n}   rise = {r}"
  IO.println s!"bit {r+6} counting from zero = {bit n r}   upper visitor = {high}"
  IO.println s!"T^{i}({n}) = T^{j}({p}) = {meeting}   odd moves each = {cost}"

end SwitchFork

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    for t in [0,61,210013] do SwitchFork.showVisit t
    return 0
  for a in args do
    let some t := a.toNat? | do
      IO.eprintln "Use nonnegative indices t, or omit them for the matched examples."
      return 2
    SwitchFork.showVisit t
  return 0
