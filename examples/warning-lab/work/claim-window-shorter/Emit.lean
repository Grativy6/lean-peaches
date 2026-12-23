import ShortList
open Window.Rung Window.Samples

-- Optional ordinary evaluation for a bit-for-bit cross-check.
-- The proof files import neither this program nor its answer.
private def chunks (x : Nat) : Nat → List Nat → List Nat
  | 0, tail => x :: tail
  | j+1, tail =>
    let width := 64*2^j
    chunks (x%2^width) j (chunks (x >>> width) j tail)

def main : IO Unit := do
  for i in [:25] do
    let k := 16+2*i
    for s in seeds k 32 do
      let mut z := s
      for j in [:15] do
        let size := 2^(j+1)
        let x := z.r
        let words := if j<5 then [x] else chunks (x%2^size) (j-5) [x >>> size]
        IO.println s!"{k} {s.r} {s.a} {s.v} {j} {String.intercalate " " (words.map toString)}"
        if j<14 then z := up k z j
