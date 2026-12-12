/-!
Keep the order, or keep the peak.
Lean 4 alone. Run lean --run examples/ClockOrder.lean, or give signed
changes as arguments, for example lean --run examples/ClockOrder.lean 4 -5 2.

For a certified route with live sites in one band, a largest running
score selects a site that can stand alone. Include the initial zero.
This reader takes the last maximum. The checks below cover the two
concrete routes. See WORKSHOP.md for the precise comparison.
-/
namespace ClockOrder

/-- Zero-based index and value of the last maximum, including zero. -/
def locate : List Int → Nat × Int
  | [] => (0,0)
  | d::ds =>
    let p := locate ds
    if 0 ≤ d+p.2 then (p.1+1,d+p.2) else (0,0)

def scores (ds : List Int) : List Int := ds.scanl (· + ·) 0

def showRun (ds : List Int) (sites : List Nat := []) : IO Unit := do
  let p := locate ds
  IO.println s!"Changes {ds}    Running score {scores ds}"
  if let some x := sites[p.1]? then
    IO.println s!"Sites {sites}    Keep site {p.1+1}, value {x}.\n"
  else
    IO.println s!"Last maximum {p.2} at site {p.1+1}."

def step (x : Nat) := if x%2=0 then x/2 else (3*x+1)/2
def walk : Nat → Nat → Nat
  | 0,x => x
  | n+1,x => walk n (step x)

/-- Replay the four actual records in the first example. -/
theorem example_edges :
    walk 12 559=3*897+2 ∧ walk 7 (3*559+2)=1063 ∧
    walk 7 (3*897+2)=569 ∧ walk 12 1065=3*569+2 := by decide +kernel

/-- Actual meetings when the first switch alone is kept on the
backward-first route, and when only the middle switch is kept on
the forward-first route. The site index is zero-based inside Lean. -/
theorem keep :
    locate [-12,7] = (0,0) ∧ 3*897+2 = walk 5 (3*1063+2) ∧
    locate [7,-12] = (1,7) ∧ walk 7 897 = 569 ∧
    3*569+2 = walk 12 (3*1065+2) := by decide +kernel

/-- All other single positions and direct erasure fail at the
same recorded splits. This places no restriction on later meetings. -/
theorem alternatives :
    (897 ≠ walk 12 559 ∧ 897 ≠ walk 5 1063 ∧ 897 ≠ walk 5 (3*1063+2)) ∧
    (walk 7 (3*897+2) ≠ walk 12 (3*1065+2) ∧ walk 7 897 ≠ walk 12 1065 ∧
      walk 7 897 ≠ walk 12 (3*1065+2)) := by decide +kernel

end ClockOrder

def main (args : List String) : IO UInt32 := do
  match args with
  | [] =>
    IO.println "Same start. Seven ticks forward and twelve back. Both finish at a score of -5."
    IO.println "Site numbers here start at one. Each change belongs to the gap between sites.\n"
    ClockOrder.showRun [-12,7] [897,559,1063]
    ClockOrder.showRun [7,-12] [897,569,1065]
    IO.println "The totals lost the order. The order changes the usable switch."
    return 0
  | _ =>
    if let some ds := args.mapM String.toInt? then
      ClockOrder.showRun ds
      IO.println "Scores only. A list of changes cannot establish that the route is valid."
      return 0
    IO.eprintln "Supply signed whole numbers, for example 7 -12."
    return 2
