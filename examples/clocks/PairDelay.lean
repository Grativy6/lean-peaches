/-! Lean 4. One window, two clocks, no dependencies.
  lean --run PairDelay.lean
  lean --run PairDelay.lean 3 1568303
  lean --run PairDelay.lean 3 1075310127 3
  lean --run PairDelay.lean power 7 2281555240181866
The second mode describes the start as 3^d+6 and never expands it.
-/
namespace PairDelay

def power (e m : Nat) : Nat :=
  if h : e=0 then 1%m
  else ((power (e/2) m)^2 * 3^(e%2))%m
termination_by e
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

def modulus (k : Nat) := 2^(7*k+5)
def read (k n : Nat) : Option Bool :=
  let m := modulus k
  let a := (243^k*(115*n+227))%m
  if a=(2^(7*k)*(115*21+227))%m then some true
  else if a=(2^(7*k)*(115*5+227))%m then some false
  else none

def powered (k d : Nat) := read k (power d (modulus k)+6)
def visitor (n : Nat) := (177147*n-222485)/262144

def report (k d : Nat) (n : Option Nat) : IO UInt32 := do
  if k<3 then
    IO.eprintln "This clock comparison begins at three repeats."
    return 2
  if let some start := n then
    if start<2 || d>start.log2 || start%3^d>1 then
      IO.eprintln "Outside the ordinary reader's range. The remainder modulo 3^d must be 0 or 1."
      return 2
    if 7*k+1>(115*start+227).log2 then
      IO.eprintln "The supplied repeat count is too large for this start."
      return 2
  else if d<2 then
    IO.eprintln "The power family starts at d = 2."
    return 2
  let out := match n with
    | some start => read k start
    | none => powered k d
  let some yes := out | do
    IO.eprintln "Outside the two terminal classes. This reader has no answer here."
    return 2
  let T := 12*k+5
  let input := match n with
    | some start => toString start
    | none => s!"3^{d}+6"
  IO.println s!"Start {input}. {k} four-and-one repeats. Allowance {d} extra odd moves."
  if yes then
    let who := match n with
      | some start => toString (visitor start)
      | none => "floor((177147*n-222485)/262144)"
    IO.println s!"  First qualifying meeting at step {T}. Smaller partner {who} takes {T-29} steps."
    IO.println "  The original is still above its start. This partner spends 11 fewer odd moves."
  else
    IO.println s!"  No qualifying meeting through step {T}. Later meetings stay open."
  return 0

end PairDelay

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    for n in [1568303,35122735] do
      let code ← PairDelay.report 3 0 (some n)
      if code != 0 then return code
    return ← PairDelay.report 7 2281555240181866 none
  match args with
  | ["power",a,b] =>
    if let (some k,some d) := (a.toNat?,b.toNat?) then
      return ← PairDelay.report k d none
  | [a,b] =>
    if let (some k,some n) := (a.toNat?,b.toNat?) then
      return ← PairDelay.report k 0 (some n)
  | [a,b,c] =>
    if let (some k,some n,some d) := (a.toNat?,b.toNat?,c.toNat?) then
      return ← PairDelay.report k d (some n)
  | _ => pure ()
  IO.eprintln "Usage  lean --run PairDelay.lean repeats start [allowance]  or  power repeats exponent"
  return 2
