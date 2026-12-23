import Words
open Window.EvenRoot

-- Separate samples for the display. None used in the 64-place proof.
def emit (m j : ℕ) (offsets : List ℕ) : IO Unit := do
  let y := readWord m j 25
  IO.println s!"{2*m} {j} length {y.log2+1}"
  for i in offsets do
    IO.println s!"{2*m} {j} {i} {(y >>> i) % 2^96}"

def main : IO Unit := do
  emit 9 0 [0,1,128,8192,1048576,16777216,33554432,134217728,301989824,48946510]
  emit 9 1 [0,1,128,8192,1048576,16777216,33554432,134217728,301989824,183432092,15340575]
  emit 10 0 [0,1,128,8192,1048576,16777216,33554432,134217728,335544256,147848549]
  emit 10 1 [0,1,128,8192,1048576,16777216,33554432,134217728,335544256,60971787]
