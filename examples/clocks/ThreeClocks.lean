/-! Three clocks on one parity record. Plain Lean 4, no imports.
The optional length sets the shared prefix. --read uses the original start modulo m. -/
namespace ThreeClocks

def index : Nat :=
  340861967629252172858031802508078165085237597743218732974761629502196757

def start (t : Nat) := 852989 + 8957952*t
def target (t : Nat) := 599081 + 6291456*t

-- Any last-residue case beyond the two early ones needs the binary scope.
def first11 (t : Nat) : Option Nat :=
  if t%243 = 53 then some 3
  else if t%243 = 150 then some 19
  else if t%2^238 = index then some 415
  else none

def arm (bit : Bool) := if bit then index else index%2^237

def at3 : List Nat := [53,260,269,296,342,350,431,506,539,620,670]
def at19 : List Nat := [114,123,150,204,285,360,393,474,524,561,636]

def fits (m z : Nat) (bit : Bool) (r : Nat) : Bool :=
  z % (m.gcd (2^250)) == start (arm bit) % (m.gcd (2^250)) &&
  z % (m.gcd (3^13)) == start r % (m.gcd (3^13))

def outcome (d h : Nat) (bit : Bool) (r : Nat) : Bool :=
  (d == 12 && decide (r=706 ∨ (r ∈ at3 ∧ 3 ≤ h) ∨ (r ∈ at19 ∧ 19 ≤ h))) ||
  (d == 11 && ((r%243 == 53 && decide (3 ≤ h)) || (r%243 == 150 && decide (19 ≤ h)))) ||
  (h == 415 && decide (6 ≤ d) && bit)

def possible (m z d h : Nat) (yes : Bool) : Bool :=
  [false,true].any fun bit => (List.range 729).any fun r =>
    fits m z bit r && outcome d h bit r == yes

def status (m z d h : Nat) := (possible m z d h true, possible m z d h false)

def label : Bool × Bool → String
  | (true, true) => "OPEN     Both answers occur."
  | (true, false) => "YES      Every compatible start has a meeting by the deadline."
  | (false, true) => "NO       No compatible start has a meeting by the deadline."
  | (false, false) => "OUTSIDE  No start in this family sends that remainder."

def query (m z d h : Nat) : IO UInt32 := do
  unless m>0 ∧ z<m ∧ d≤12 ∧ h≤415 do
    IO.eprintln "Use a positive modulus, a smaller remainder, 0..12 extra odds and a deadline in 0..415."
    return 2
  IO.println s!"On the 237-bit family, n mod {m} = {z}. By step {h} with {d} extra odd moves?"
  IO.println (label (status m z d h))
  return 0

def walk (x count : Nat) : Nat × Nat := Id.run do
  let mut v := x
  let mut odds := 0
  for _ in [:count] do
    odds := odds+v%2
    v := if v%2=0 then v/2 else 3*v+1
  return (v,odds)

def replay (n p i j fee : Nat) : Bool :=
  let a := walk n i
  let b := walk p j
  decide (p<n ∧ p%12=5 ∧ a.1=b.1 ∧ b.2=a.2+fee)

def address (len r : Nat) : IO Nat := do
  for i in [:243] do
    let t := index + 2^(max 238 len)*i
    if t%243=r then return t
  throw (IO.userError "No index with the requested residue")

def sameInputs (x y len : Nat) : Bool := Id.run do
  let mut a := x
  let mut b := y
  for _ in [:len] do
    if a%2 ≠ b%2 then return false
    a := if a%2=0 then a/2 else (3*a+1)/2
    b := if b%2=0 then b/2 else (3*b+1)/2
  return true

def showRow (len r : Nat) : IO Unit := do
  let t ← address len r
  let n := start t
  unless t%2^238=index && sameInputs n (start index) len do
    throw (IO.userError "Parity record mismatch")
  unless replay n (target t) 415 430 6 do
    throw (IO.userError "Six-move replay failed")
  let label ← match first11 t with
    | none => throw (IO.userError "Index outside the certified input family")
    | some i => do
      let (p,j,fee) := if i=3 then (1610612736*(t/243)+351917033,31,11)
        else if i=19 then (1610612736*(t/243)+994836521,47,11)
        else (target t,430,6)
      unless replay n p i j fee do throw (IO.userError "Visitor replay failed")
      pure s!"{i}  (visitor at {j})"
  IO.println s!"t % 243 = {r}    |    415    |    {label}"

def demo (len : Nat) : IO Unit := do
  IO.println s!"{len} shared shortcut input parities. First meetings on the original clock."
  IO.println "Index reading    |  +6 odds  |  +11 odds"
  for r in [53,150,129,137] do showRow len r
  IO.println "Meeting values and odd counts replayed here. First times use the companion proofs."
  IO.println "\nA smaller record of the fourth row keeps its index residue but loses one binary choice."
  for h in [414,415] do
    let _ ← query 531441 463703 11 h
  IO.println "The whole 237-bit family also includes the other binary choice."
  unless replay 6325167101 6240032681 0 31 12 do throw (IO.userError "Direct replay failed")
  IO.println "\nAt twelve extra odds, 6240032681 reaches 6325167101 in 31 steps."
  IO.println "The original stays at step 0. Its index is 706 modulo 729."

end ThreeClocks

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    ThreeClocks.demo 137
    return 0
  if let ["--read",m,z,d,h] := args then
    if let [some m, some z, some d, some h] := [m,z,d,h].map String.toNat? then
      return ← ThreeClocks.query m z d h
  if let [arg] := args then
    if let some len := arg.toNat? then
      if len ≤ 4096 then
        ThreeClocks.demo len
        return 0
  IO.eprintln "Usage  lean --run ThreeClocks.lean [shared prefix length, 0 to 4096]"
  IO.eprintln "       lean --run ThreeClocks.lean --read MODULUS REMAINDER ALLOWANCE DEADLINE"
  return 2
