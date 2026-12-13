/-! Standalone Lean 4. Run without arguments to see three different
effects of allowing one more odd move. A visitor is a smaller
positive start and has its own ordinary Collatz clock.
-/
namespace GuestClock

abbrev Times := List (Nat × Nat × Nat)

def unpack (x : Nat) : Nat × Nat :=
  if 0<x ∧ x%8=0 then
    let inner := unpack (x/8)
    (inner.1+1,inner.2)
  else (0,x)
termination_by x
decreasing_by omega

def identify (n : Nat) : Option (Nat × Nat) :=
  let (k,u) := unpack (n+5)
  if 10≤k ∧ n+5=8^k*u ∧ 9^k*u%16=15 then some (k,u) else none

def start (n b : Nat) := 3^(2*b+1)*(n+5)/2^(3*b+2)-5

def report (n k u d : Nat) : Nat × Times :=
  if d=1 ∧ n%3=2 then (0,[((2*n-1)/3,2,1)])
  else
    let v := (9^k*u-7)/8
    let core := [(start n 0,5*k+1,2*k), (start n 1,5*k-4,2*k-2),
      (start n 2,5*k-9,2*k-4), (n-2,5*k+4,2*k+1)]
    let full := if d=1 ∧ n%3=1 then ((2*n-5)/3,5*k+6,2*k+2)::core else core
    let short := (if k<18 then [(v,1,1)] else []) ++
      (if k<12 then [(2*v,2,1)] else []) ++
      (if k<16 then [((4*v-1)/3,4,2)] else [])
    (5*k+4,full ++ short)

def showStart (n : Nat) : IO UInt32 := do
  let some (k,u) := identify n | do
    IO.eprintln s!"{n} is outside this family. No timing claim."
    return 2
  IO.println s!"\n{n} = 8^{k} × {u} − 5. Remainder {n%3} modulo three."
  for d in [0,1] do
    let (tick,visitors) := report n k u d
    IO.println s!"Extra odd moves allowed {d}  |  First meeting at step {tick}  |  Visitors {visitors.length}"
    IO.println "  Smaller start  |  Visitor steps  |  Odd moves"
    for (p,j,a) in visitors do
      IO.println s!"  {p}  |  {j}  |  {a}"
  return 0

end GuestClock

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    for u in [47,15,31] do
      let code ← GuestClock.showStart (8^18*u-5)
      if code != 0 then return code
    return 0
  if let [input] := args then
    if let some n := input.toNat? then
      return ← GuestClock.showStart n
  IO.eprintln "Usage  lean --run GuestClock.lean [positive-start]"
  return 2
