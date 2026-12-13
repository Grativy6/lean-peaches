/-! Plain Lean 4. Is there a smaller checkpoint visitor by
ordinary tick six, with zero extra odd moves? -/
namespace SixthTick

inductive Reading where
  | yes | no | first | upper
deriving DecidableEq, Repr

/-- Input is the remainder modulo 64 of a checkpoint. -/
def classify (r : Nat) : Reading :=
  if r=5 then .first
  else if r=53 then .upper
  else if r ∈ [13,29,37,45] then .yes
  else .no

def detail (n : Nat) : Bool :=
  match classify (n%64) with
  | .first => n != 5
  | .upper => n%128 < 64
  | _ => false

def answer (r : Nat) (bit : Bool) : Bool :=
  match classify r with
  | .yes => true
  | .no => false
  | .first | .upper => bit

def exactAnswer (n : Nat) := answer (n%64) (detail n)

def showPartial (r : Nat) : IO Unit := do
  unless r<64 && r%4==1 do
    throw (IO.userError "A checkpoint remainder must be 1 modulo 4 and below 64.")
  IO.println s!"Remainder {r} modulo 64"
  match classify r with
  | .yes => IO.println "Yes for every checkpoint with this reading."
  | .no => IO.println "No through tick six for every checkpoint with this reading."
  | .first =>
    IO.println "Open. Is the original target exactly 5? Only 5 misses."
    IO.println "5 and 389 agree even modulo 384. The second has visitor 293."
  | .upper =>
    IO.println "Open. The next binary digit settles it."
    IO.println "53 is a yes. 245 is a no through tick six."

def showTarget (n : Nat) : IO Unit := do
  unless n%12=5 do throw (IO.userError "A checkpoint must be 5 modulo 12.")
  IO.println s!"{n} leaves {n%64} modulo 64. Visitor by tick six? {exactAnswer n}"

end SixthTick

def main (args : List String) : IO Unit := do
  IO.println "Ordinary Collatz clock, checkpoint starts, zero extra odd moves."
  match args with
  | [] =>
    for r in [5,53,13,1] do SixthTick.showPartial r
    for n in [5,389,53,245] do SixthTick.showTarget n
  | [flag,term] =>
    let some n := term.toNat? | throw (IO.userError "Expected a natural number.")
    if flag="--target" then SixthTick.showTarget n
    else if flag="--remainder" then SixthTick.showPartial n
    else throw (IO.userError "Choose --target or --remainder.")
  | _ => throw (IO.userError "Use no arguments, --target n or --remainder r.")
