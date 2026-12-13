/-! Standalone Lean 4. Given an index t in 236201 + 4478976t,
compare its final score with every earlier prefix and the new
smaller-checkpoint rule. No network, Mathlib or project import.
-/
namespace EarlierScore

def number (t : Nat) := 236201+4478976*t
def needed (depth : Nat) := (306*depth+2805)/485

structure Packet where
  value : Nat
  score : Nat
  first : Option Nat
  deriving Repr

def tick (i : Nat) (p : Packet) : Packet :=
  let even := p.value%2=0
  let x := if even then p.value/2 else (3*p.value+1)/2
  let s := p.score+(if even then 0 else 1)
  let first := if 11≤i ∧ s<needed (i-11) then p.first.or (some i) else p.first
  ⟨x,s,first⟩

def scan (n : Nat) : Nat → Packet
  | 0 => ⟨n,0,none⟩
  | t+1 => tick (t+1) (scan n t)

def branch (t d : Nat) : Bool := 33≤d && t%2^33==3130427236
def openAt (t d : Nat) : Bool :=
  (scan (number t) (11+d)).first.isNone && !branch t d

def showIndex (t d : Nat) : IO Unit := do
  let stamp := scan (number t) (11+d)
  IO.println s!"\nIndex {t}  |  Start {number t}  |  Shortcut {11+d}"
  IO.println s!"Final score {stamp.score}  |  Minimum needed here {needed d}"
  match stamp.first with
  | some step => IO.println s!"The first low score was at shortcut {step}. A finish or a smaller checkpoint follows."
  | none => IO.println "All prefix scores pass."
  if branch t d then IO.println "The two clocks give a smaller checkpoint on the 33-bit branch."
  if openAt t d then IO.println "Open under these tests."

end EarlierScore

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    for (t,d) in [(1339236,24),(3436388,24),(3130427236,33)] do
      EarlierScore.showIndex t d
    return 0
  if let [index,depth] := args then
    if let some t := index.toNat? then
      if let some d := depth.toNat? then
        if d≤352 then
          EarlierScore.showIndex t d
          return 0
  IO.eprintln "Usage  lean --run EarlierScore.lean INDEX EXTRA_BITS   (natural index, 0 to 352 extra bits)"
  return 2
