import TwoStreamsHere
open Window.Turn

/- Selected 96-bit windows. The proof of absence uses the full
   integer mask. These samples are for the independent display. -/
def emit (j : ℕ) (offsets : List ℕ) : IO Unit := do
  let y := newton (seed j) 28
  IO.println s!"{j} length {y.log2+1}"
  for i in offsets do
    IO.println s!"{j} {i} {(y >>> i) % 2^96}"

def main : IO Unit := do
  emit 0 [0,1,128,8192,1048576,16777216,33554432,134217728,268435392,55081184]
  emit 1 [0,1,128,8192,1048576,16777216,33554432,134217728,268435392,57787229]
