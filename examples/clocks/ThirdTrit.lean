/-! A two-row Collatz example. Run this file with plain Lean 4.
The optional argument is an index in 236201 + 4478976 * index.
Two local return formulas are available. Each displayed meeting
is replayed on the ordinary clock before it is printed. -/
namespace ThirdTrit

def number (k : Nat) := 236201 + 4478976*k

def observe (n : Nat) : Nat → Nat × Nat
  | 0 => (n,0)
  | t+1 =>
    let (x,c) := observe n t
    if x%2=0 then (x/2,c) else ((3*x+1)/2,c+1)

def candidate (x : Nat) : Option (Nat × Nat) :=
  if x%27=20 then some ((8*x-7)/9,5)
  else if x%9=4 then some ((4*x-1)/3,3)
  else none

def step (n : Nat) := if n%2=0 then n/2 else 3*n+1

def walk (n : Nat) : Nat → Nat
  | 0 => n
  | t+1 => step (walk n t)

def checked (n t : Nat) : Option (Nat × Nat) :=
  let (x,c) := observe n t
  match candidate x with
  | none => none
  | some (p,j) =>
    if p<n ∧ p%12=5 ∧ walk n (t+c)=x ∧ walk p j=x then some (p,j) else none

def showRow (k t : Nat) : IO Unit := do
  let n := number k
  let (x,c) := observe n t
  IO.println s!"\nIndex {k}  |  Start {n}  |  Shortcut {t}"
  IO.println s!"Odd steps {c}  |  Mod 9  {x%9}  |  Mod 27  {x%27}"
  match checked n t with
  | none => IO.println "Open here. Neither formula gives a checked smaller checkpoint."
  | some (p,j) =>
    IO.println s!"Both reach {x}. The start takes {t+c} ordinary steps, {p} takes {j}."

end ThirdTrit

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    for (k,t) in [(137,19),(225,19),(137,29)] do
      ThirdTrit.showRow k t
    return 0
  if let [index,time] := args then
    if let some k := index.toNat? then
      if let some t := time.toNat? then
        if t≤363 then
          ThirdTrit.showRow k t
          return 0
  IO.eprintln "Usage  lean --run ThirdTrit.lean INDEX SHORTCUT   (natural index, 0 to 363 shortcuts)"
  return 2
