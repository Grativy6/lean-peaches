import KSwaps

/- Executable comparison only. Emit the 2^21 labels in mask order in
   bounded batches, so the proof and its replay need no stored trace. -/
open Window.K
#eval do
  let positions := List.range 21
  for batch in List.range 512 do
    let values := (List.range 4096).map fun (i : Nat) =>
      let mask := batch * 4096 + i
      toString (fast 10 (positions.map fun j => mask.testBit j))
    IO.println (String.intercalate "," values)
