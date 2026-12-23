import KSwaps

/- A reproducible finite interface check for the browser, separate from
   the all-n theorem. Include every prefix and its complement with the empty and full pair counted once. -/
open Window.K
#eval do
  let pos := List.range 29
  let mut out : Array String := #[]
  let mut m : Nat := 29
  for i in [:4125] do
    m := (1664525*m+1013904223)%536870912
    let a : Nat := if i < 29 then 2^i-1 else m
    for x in ([a,536870911-a] : List Nat) do
      let w := fast 14 (pos.map fun j => Nat.testBit x j)
      out := out.push (toString x ++ " " ++ toString w)
  IO.println (String.intercalate "\n" out.toList)
