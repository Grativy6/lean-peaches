/-! Run with plain Lean 4. Optional argument = matching parity length.
This example uses only two progressions. The companion proof supplies
the lower bounds on first meeting times. This program independently
walks each reported meeting using ordinary Collatz steps. -/
namespace ParityTwins

def firstStart : Nat := 1825102951421
def secondStart (i : Nat) := 25748137899005+53496602689536*i

-- Maintain 326 + 729*i = 2^d*u. One of u and u+729 is even.
def lift : Nat → Nat × Nat
  | 0 => (0,326)
  | d+1 =>
    let (i,u) := lift d
    if u%2=0 then (i,u/2) else (i+2^d,(u+729)/2)

def index (d : Nat) :=
  let (i,u) := lift d
  if u%2=1 then i else i+2^d

def bit (n : Nat) := decide (n%6561=4433)

-- Domain of the decoder is the two rows and allowances 0 through 12.
def answer (tag : Bool) (allow : Nat) : Option Nat :=
  if allow>12 then none else some (if allow=12 ∧ tag=true then 3 else 31)

def step (n : Nat) := if n%2=0 then n/2 else 3*n+1
def shortcut (n : Nat) := if n%2=0 then n/2 else (3*n+1)/2

def walk (x k : Nat) : Nat × Nat := Id.run do
  let mut n := x
  let mut cost := 0
  for _ in [:k] do
    cost := cost+n%2
    n := step n
  return (n,cost)

def showMeeting (n allow : Nat) : IO Unit := do
  let some t := answer (bit n) allow | throw (IO.userError "Outside the checked allowance range")
  let (x,c) := walk n t
  let (p,j) := if t=3 then (900268869161,33) else ((x-1)/3,1)
  let (y,b) := walk p j
  unless p<n ∧ p%12=5 ∧ y=x ∧ b≤c+allow do
    throw (IO.userError "Meeting failed ordinary replay")
  IO.println s!"  Allow {allow} extra odd moves  |  first step {t}  |  partner {p} takes {j}"
  IO.println s!"  Common value {x}  |  odd moves {c} and {b}"

def showPair (length : Nat) : IO Unit := do
  let other := secondStart (index (length-25))
  let mut a := firstStart
  let mut b := other
  for _ in [:length] do
    unless a%2=b%2 do throw (IO.userError "Parity split too early")
    a := shortcut a
    b := shortcut b
  unless a%2≠b%2 do throw (IO.userError "Missing split")
  IO.println s!"Same shortcut parities for {length} steps. First difference at step {length+1}."
  IO.println "The cutoff below is on the original clock. The partner gets its own clock."
  for n in [firstStart,other] do
    IO.println s!"\nStart {n}  |  mod 2187 = {n%2187}  |  mod 6561 = {n%6561}"
    for d in [11,12] do showMeeting n d
  IO.println "\nEach meeting replayed. The earliest times use ParityTwinsProof and CollatzMarks.Side."

end ParityTwins

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    ParityTwins.showPair 137
    return 0
  if let [s] := args then
    if let some length := s.toNat? then
      if 25≤length ∧ length≤4096 then
        ParityTwins.showPair length
        return 0
  IO.eprintln "Usage  lean --run ParityTwins.lean [MATCHING_STEPS]   (25 through 4096)"
  return 2
