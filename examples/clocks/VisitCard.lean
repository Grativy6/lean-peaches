/-! Plain Lean 4. The question is whether the first qualifying meeting
is at tick five or six. A card retains n modulo eight and 3^13.
The two scopes differ by whether prior exclusions have been checked. -/
namespace VisitCard

def fifth : List Nat := [113742,160398,383472,265374,501570,107910,285057,462204,
  521253,451269,243018,329202,209511,395178,5420]

def index (n : Nat) := n/12%531441
def low (n : Nat) := n%8
def fourthBit (n : Nat) := decide (8 ≤ n%16)

def possible (q b : Nat) : Bool :=
  decide ((b=5 ∧ q ∈ fifth) ∨ (b=1 ∧ q=182913))

def forced (filtered : Bool) (q b : Nat) :=
  filtered && b==5 && q==395178

def openQuestion (filtered : Bool) (q b : Nat) :=
  possible q b && !forced filtered q b

/-- For the 15+1 possible cases only, show the two possible binary
rows. The old filter removes row 2037 at ternary column 725. -/
def sample (q row : Nat) :=
  let n := 5+12*q
  n+6377292*((91*((row+2048-n%2048)/4))%512)

def witness (q b : Nat) (yes : Bool) : Nat :=
  if b=1 then sample q (if yes then 1193 else 993)
  else if q=395178 then (if yes then 4742141 else 476661749)
  else sample q (if yes then 637 else 2037)

def showCard (n : Nat) : IO Unit := do
  let q := index n
  let b := low n
  IO.println s!"Remainders {n%1594323} mod 1594323 and {b} mod 8"
  if !possible q b then
    IO.println "No first meeting at tick five or six. Earlier and later meetings are separate questions."
  else
    let tick := if b=1 then 6 else 5
    IO.println s!"Before the earlier filters, open. {witness q b true} first meets at {tick}. {witness q b false} does not."
    if !openQuestion true q b then
      IO.println "If the target is known to survive the earlier filters, the answer is tick five."
      IO.println "The other row, 2037 mod 2048, was excluded. Its first meeting here is at seven."
    else
      IO.println s!"Both witnesses survive. The next binary digit is {fourthBit (witness q b true)} on the yes path and {fourthBit (witness q b false)} on the no path."

def demo : IO Unit := do
  IO.println "First visit at tick five or six? Twelve extra odd moves allowed."
  IO.println "Starting cases are 1 mod 8, 125 mod 128 or 2037 mod 2048, always 5 mod 12."
  for n in [4742141,395457149,14949545] do
    IO.println ""
    showCard n

end VisitCard

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    VisitCard.demo
    return 0
  if let ["--read",a,b] := args then
    if let (some r,some bit) := (a.toNat?,b.toNat?) then
      if r<1594323 ∧ r%3=2 ∧ (bit=1 ∨ bit=5) then
        for k in [:8] do
          let n := r+1594323*k
          if n%8=bit ∧ n%12=5 then
            IO.println "Checkpoints in 1 mod 8, 125 mod 128 or 2037 mod 2048. Twelve extra odd moves."
            VisitCard.showCard n
            return 0
  IO.eprintln "Use --read R B where R is 2 mod 3 below 1594323 and B is 1 or 5."
  return 2
