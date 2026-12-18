import Chorus
open Chair Chorus

/- Fictional seats only. Bit 0 denotes chair A. A set bit in a starting
mask means No. A set bit in a query means that seat submits a Yes. -/
def mask (s : Nat) : Votes 4 := fun i => s.testBit i.val
def ballot (s : Nat) : Votes 4 := refusals (mask s)
def pendingGate (s : Nat) : Gate 4 := ⟨17, 5, ballot s, by decide⟩

def changes (b : Nat) (i : Fin 4) : Option Bool :=
  match b / 3^i.val % 3 with
  | 0 => none
  | 1 => some true
  | _ => some false

def bits (v : Votes 4) : Nat :=
  ((List.finRange 4).map fun i => if v i then 0 else 2^i.val).sum

def updated (s b : Nat) : Nat :=
  let g := pendingGate s
  match applyBatch g (ownBatch g (changes b)) with
  | none => 1000
  | some h => if h.scope = 17 ∧ h.rev = 6 then bits h.choices else 1001

def bad (s i : Nat) (e : Event 4) : Nat :=
  let g := pendingGate s
  let b : Batch 4 := fun j => if j.val = i then some e else
    some (self g j (!(g.choices j)))
  if (applyBatch g b).isNone then 1 else 0

def invalid (s : Nat) : Nat :=
  let g := pendingGate s
  ((List.finRange 4).map fun i =>
    let e := self g i (!(g.choices i))
    let j := i + 1
    ([{e with principal := none},{e with principal := some j},{e with scope := 18},
       {e with base := 4},{e with base := 6},self g j e.choice].map (bad s i.val)).sum).sum

def showCase (s : Nat) : List Nat :=
  let v := ballot s
  let k := nays v
  [s,k,pack (exactCount k) v,invalid s] ++
    ((List.range 16).map fun y => if release v (mask y) then 1 else 0) ++
    ((List.range 81).map fun b => updated s b)

def main : IO Unit := do
  IO.println (repr (((List.range 16).map showCase) ++
    [((List.range 18).map (Chorus.choose 17))]))
