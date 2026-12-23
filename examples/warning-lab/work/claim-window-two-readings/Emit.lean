import Climb
open Window.Samples

-- Export little-endian words with a balanced split. Keep this driver
-- outside the theorem imports. One extra word covers the two top bits.
private def limbs (x : Nat) : Nat → List Nat → List Nat
  | 0, acc => x :: acc
  | j+1, acc =>
    let w := 64*2^j
    limbs (x%2^w) j (limbs (x >>> w) j acc)

def main : IO Unit := do
  for j in [10,13,16,19] do
    for i in [:16] do
      let x := climb 4 i j
      let w := 2^(j+1)
      let words := limbs (x%2^w) (j-5) [x >>> w]
      IO.println s!"{j} {i} {String.intercalate " " (words.map toString)}"
