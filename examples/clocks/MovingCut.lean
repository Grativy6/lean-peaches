/-! Plain Lean 4. Compare the target at ticks zero through three,
with at most twelve more odd updates on any smaller checkpoint. -/
namespace MovingCutDemo

def probe : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => false
  | f+1, s, h, x =>
    if x%3=0 then false
    else if x%12=5 ∧ 2^s < 3^h then true
    else if h=12 ∨ h+7<s then false
    else probe f (s+1) h (2*x) ||
      (x%3 == 2 && probe f (s+1) (h+1) ((2*x-1)/3))

def direct (n : Nat) := probe 20 0 0 n

def one (n : Nat) :=
  direct n || (probe 16 4 0 (16*n+5) || probe 14 6 0 (64*n+21))

def three (n : Nat) :=
  one n || (n%8 == 5 && (probe 20 0 0 (n-1) || probe 20 0 1 ((n-2)/3)))

def other (n : Nat) := n+4*3^14
def split (n : Nat) := three n != three (other n)

def describe (n : Nat) : String :=
  if direct n then "First at 0"
  else if one n then "First at 1"
  else if three n then "First at 3"
  else "No meeting through 3 at this budget"

def showPair (n : Nat) : IO Unit := do
  let m := other n
  unless n%12=5 ∧ m%12=5 ∧ n%3^14=m%3^14 ∧ n%8≠m%8 do
    throw (IO.userError "Invalid comparison")
  IO.println s!"Only the remainder {n%1594323} modulo 1594323 is supplied."
  IO.println s!"  {n}  |  {n%8} mod 8  |  {describe n}"
  IO.println s!"  {m}  |  {m%8} mod 8  |  {describe m}"
  if split n then
    IO.println "OPEN through 3. The target's remainder modulo 8 separates the answers."
  else
    IO.println "Both choices give the same result through 3."

def walk (x ticks : Nat) : Nat × Nat := Id.run do
  let mut y := x
  let mut odd := 0
  for _ in [:ticks] do
    odd := odd+y%2
    y := if y%2=0 then y/2 else 3*y+1
  return (y,odd)

def visit (n i p j : Nat) : IO Unit := do
  let a := walk n i
  let b := walk p j
  unless n%12=5 ∧ p<n ∧ p%12=5 ∧ a.1=b.1 ∧ b.2≤a.2+12 do
    throw (IO.userError "Ordinary walk did not match")
  IO.println s!"{n} at tick {i} meets {p} at tick {j}. Common value {a.1}."

def demo : IO Unit := do
  IO.println "A smaller checkpoint may use twelve extra odd updates."
  showPair 6653
  IO.println ""
  visit 137 0 125 18
  visit 802697 1 395945 31
  visit 6653 3 3113 20

end MovingCutDemo

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    MovingCutDemo.demo
    return 0
  if let [flag,arg] := args then
    if let some z := arg.toNat? then
      if flag="--target" ∧ z%12=5 then
        IO.println (MovingCutDemo.describe z)
        return 0
      if flag="--read" ∧ z<1594323 ∧ z%3=2 then
        for j in [:4] do
          let n := z+1594323*j
          if n%12=5 then
            MovingCutDemo.showPair n
            return 0
  IO.eprintln "Use --target N for N%12=5, or --read Z for 0≤Z<1594323 and Z%3=2."
  return 2
