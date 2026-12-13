/-! Plain Lean 4. The target clock stays at zero. Ask for the
twelve-odd direct test or compare three exact minima in column 137. -/
namespace DirectColumn

def probe : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => false
  | f+1, s, h, x =>
    if x%3=0 then false
    else if x%12=5 ∧ 2^s < 3^h then true
    else if h=12 ∨ h+7<s then false
    else probe f (s+1) h (2*x) ||
      (x%3 == 2 && probe f (s+1) (h+1) ((2*x-1)/3))

def hit (n : Nat) := probe 20 0 0 n

def column (r : Nat) := 547*((r+2187-5)/3)%729

def population (r : Nat) :=
  ((List.range 729).map fun u => (hit (5+12*(column r+729*u))).toNat).sum

def report (r : Nat) : IO Unit := do
  let yes := population r
  IO.println s!"Target mod 2187 = {r}. Direct visits within 12 odd moves."
  IO.println s!"{yes} yes, {729-yes} no among 729 higher readings."
  if yes = 0 then IO.println "NO at this budget. Higher budgets remain open here."
  else if yes = 729 then IO.println "YES for every checkpoint in this column."
  else IO.println "OPEN on this reading. More forward parity bits alone cannot settle it."

def short (x : Nat) := if x%2=0 then x/2 else (3*x+1)/2

def race (length b p stride h j : Nat) : IO Unit := do
  -- Adjust one binary place at a time while leaving the terminal trits fixed.
  let mut q := 0
  let mut power := 1
  for _ in [:length] do
    if (b+57395628*q)%(8*power) ≠ 137%(8*power) then q := q+power
    power := 2*power
  let n := b+57395628*q
  let guest := p+stride*q
  unless n%12=5 ∧ guest%12=5 ∧ guest<n ∧ n%531441=61373 ∧ n%2187=137 do
    throw (IO.userError "Wrong input family")
  let mut x := n
  let mut y := 137
  for _ in [:length] do
    unless x%2=y%2 do throw (IO.userError "Parity record differs")
    x := short x
    y := short y
  x := guest
  let mut fee := 0
  for _ in [:j] do
    fee := fee+x%2
    x := if x%2=0 then x/2 else 3*x+1
  unless x=n ∧ fee=h ∧ (hit n = decide (h≤12)) do
    throw (IO.userError "Direct witness or decision mismatch")
  IO.println s!"Next trit {n/531441%3}   |   {h} odd   |   {j} ticks   |   twelve enough? {hit n}"
  IO.println s!"  {guest} reaches {n}"

def demo (length : Nat) : IO Unit := do
  report 137
  IO.println s!"\n{length} matching shortcut parities. All targets read 61373 modulo 531441."
  race length 61373 40361 37748736 13 33
  race length 2187137 958973 25165824 14 35
  race length 4312901 4254845 56623104 12 31
  IO.println "The walks replay the visits. The companion proofs establish both minima."

end DirectColumn

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    DirectColumn.demo 137
    return 0
  if let [arg] := args then
    if let some k := arg.toNat? then
      if k ≤ 4096 then
        DirectColumn.demo k
        return 0
  if let [option,arg] := args then
    if let some n := arg.toNat? then
      if option="--column" ∧ n<2187 ∧ n%3=2 then
        DirectColumn.report n
        return 0
      if option="--target" ∧ n%12=5 then
        if DirectColumn.hit n then IO.println "YES within twelve odd moves."
        else IO.println "NO within twelve odd moves. Higher budgets remain open here."
        return 0
  IO.eprintln "Use a parity length 0..4096, --column R where 0≤R<2187 and R%3=2, or --target N where N%12=5."
  return 2
