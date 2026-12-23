import Collection
open Window.Rung Window.Samples

-- Export little-endian words with a balanced split. Keep this driver
-- outside the theorem imports. One extra word covers the variable leading digits.
private def limbs (x : Nat) : Nat → List Nat → List Nat
  | 0, acc => x :: acc
  | j+1, acc =>
    let w := 64*2^j
    limbs (x%2^w) j (limbs (x >>> w) j acc)

def main : IO Unit := do
  for s in seeds 46 16 do
    let mut live := s
    for j in [0:17] do
      let w := 2^(j+1)
      let x := live.r
      let words := if j<5 then [x] else limbs (x%2^w) (j-5) [x >>> w]
      IO.println s!"{s.r} {s.a} {s.v} {j} {String.intercalate " " (words.map toString)}"
      if j<16 then live := up 46 live j
