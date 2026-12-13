/-! Plain Lean 4. Read a pair of Collatz starts sharing 249
shortcut parities. The optional natural argument changes the
higher bits identically on the two sides. -/
namespace OneVisitor

def low : Nat :=
  120006084531954131660119614915213350606802110633766363209560854340619285

def address (m : Nat) := low+2^237*m
def start (t : Nat) := 852989+8957952*t
def partner (t : Nat) := 599081+6291456*t

-- No verdict outside the declared two classes.
def by415 (t : Nat) : Option Bool :=
  if t%2^237=low then some (decide (t/2^237%2=1)) else none

def ordinary (x : Nat) := if x%2=0 then x/2 else 3*x+1
def short (x : Nat) := if x%2=0 then x/2 else (3*x+1)/2

def walk (x k : Nat) : Nat × Nat := Id.run do
  let mut y := x
  let mut odds := 0
  for _ in [:k] do
    odds := odds + y%2
    y := ordinary y
  return (y,odds)

def display (t : Nat) : IO Unit := do
  let some yes := by415 t | throw (IO.userError "Outside the two progressions")
  let n := start t
  let (x,a) := walk n 415
  IO.println s!"\nBit {t/2^237%2}  |  Start {n}"
  IO.println s!"Step 415  |  {x}  |  {a} odd moves"
  if yes then
    let p := partner t
    let (y,b) := walk p 430
    unless p<n ∧ p%12=5 ∧ x=y ∧ a=166 ∧ b=172 do
      throw (IO.userError "Witness failed ordinary replay")
    IO.println s!"First meeting at 415. Unique partner {p} arrives at 430."
    IO.println s!"Odd moves {a} and {b}. Minimum extra at this deadline = {b-a}."
  else
    unless x%2=1 do throw (IO.userError "Expected the opposite parity")
    IO.println "No smaller checkpoint by 415 at allowance six. Later times open."

def demo (lift : Nat) : IO Unit := do
  let t := address (2*lift)
  let u := address (2*lift+1)
  let mut a := start t
  let mut b := start u
  for _ in [:249] do
    unless a%2=b%2 do throw (IO.userError "Mismatch before the end of the prefix")
    a := short a
    b := short b
  unless a%2≠b%2 do throw (IO.userError "Missing last-bit difference")
  IO.println "249 matching shortcut parities. Any smaller checkpoint by ordinary step 415?"
  IO.println "Each partner has its own clock and may use six extra odd moves."
  display t
  display u
  IO.println "\nWitness replay is local. The exclusions and uniqueness use the companion Lean proofs."

end OneVisitor

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    OneVisitor.demo 0
    return 0
  if let [arg] := args then
    if let some k := arg.toNat? then
      OneVisitor.demo k
      return 0
  IO.eprintln "Usage  lean --run OneVisitor.lean [LIFT]   (a nonnegative integer)"
  return 2
