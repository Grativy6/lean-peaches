/-! Plain Lean 4. What can one remainder tell us at the next tick?
A record retains n modulo 3^13. We compare all checkpoint starts
with the same record, then remove the known 77 mod 96 descent. -/
namespace FourthCard

def search (n : Nat) : Nat → Nat → Nat → Bool
  | 0, x, _ => decide (x<n ∧ x%12=5)
  | t+1, x, h =>
    decide (x<n ∧ x%12=5) ||
    search n t (2*x) h ||
    (decide (x%6=4 ∧ 0<h) && search n t (x/3) (h-1))

def read (n : Nat) (later : Bool) : Bool :=
  let z := (3*n+1)/4
  if later then
    if z%2=0 then search n 43 (z/2) 13 else search n 46 (3*z+1) 14
  else search n 42 z 13

/-- Choose a checkpoint with the same ternary record and a chosen
remainder r modulo 32. It suffices to request 1, 5 or 13. -/
def pick (n r : Nat) : Nat :=
  n+6377292*((3*((r+32-n%32)/4))%8)

def split (n : Nat) (later wide : Bool) : Bool :=
  let a := read (pick n 1) later
  let b := read (pick n 5) later
  (a != b) || (wide && later && !a)

def summary (n : Nat) (later wide : Bool) : String :=
  if split n later wide then "open"
  else if read (pick n 1) later then "yes" else "no"

def showCard (n : Nat) : IO Unit := do
  IO.println s!"Record {n%1594323} modulo 1594323"
  for later in [false,true] do
    let d := if later then 4 else 3
    IO.println s!"Tick {d}    full {summary n later true}    after removing 77 mod 96 {summary n later false}"

def walk (n : Nat) : IO Unit := do
  IO.println s!"{n}    through 3 {read n false}    through 4 {read n true}"

def demo : IO Unit := do
  IO.println "Smaller checkpoint visitor using up to 12 extra odd moves."
  for (x,y) in [(6381905,63777533),(38425721,6539261),(29,25509197)] do
    IO.println ""
    showCard x
    walk x
    walk y

end FourthCard

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    FourthCard.demo
    return 0
  if let [flag,arg] := args then
    if let some n := arg.toNat? then
      if flag="--target" ∧ n%12=5 then
        FourthCard.walk n
        FourthCard.showCard n
        return 0
      if flag="--read" ∧ n<1594323 ∧ n%3=2 then
        for k in [:4] do
          if (n+1594323*k)%12=5 then
            FourthCard.showCard (n+1594323*k)
            return 0
  IO.eprintln "Use --target N for N%12=5, or --read R with R below 1594323 and R%3=2."
  return 2
