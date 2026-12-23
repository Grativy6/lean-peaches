import KSwaps

/- Standalone executable check. Each batch contains 4096 messages.
   Only the verified sender in KSwaps computes these labels. -/
open Window.K
def main (args : List String) : IO Unit := do
  let [start,stop] := args | throw (IO.userError "Supply two batch indices")
  let some a := start.toNat? | throw (IO.userError "Invalid start")
  let some b := stop.toNat? | throw (IO.userError "Invalid stop")
  unless a < b && b ≤ 8192 do throw (IO.userError "Invalid interval")
  let positions := List.range 25
  for batch in [a:b] do
    let values := (List.range 4096).map fun i =>
      let mask := batch * 4096 + i
      toString (fast 12 (positions.map fun j => mask.testBit j))
    IO.println (String.intercalate "," values)
