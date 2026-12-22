import KSwaps

/- A bounded program comparison. K.fast_eq_wire relates this executable
   to the mathematical sender. Each line gives k followed by the messages
   for all subsets of 2k+1 labeled runs in increasing mask order. -/
open Window.K

#eval do
  for k in List.range 10 do
    let n := 2*k+1
    let positions := List.range n
    let values := (List.range (2^n)).map fun (mask : Nat) =>
      toString (fast k (positions.map fun i => mask.testBit i))
    IO.println (toString k ++ "," ++ String.intercalate "," values)
