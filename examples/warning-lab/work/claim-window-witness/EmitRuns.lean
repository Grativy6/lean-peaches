import Climb
open Window.Samples

private def limbs (x : Nat) : Nat → List Nat → List Nat
  | 0, acc => x :: acc
  | j+1, acc =>
    let w := 64*2^j
    limbs (x%2^w) j (limbs (x >>> w) j acc)

def main : IO Unit := do
  for i in [0:16] do
    let r := climb 4 i 19
    let words := limbs (r%2^1048576) 14 [r >>> 1048576]
    IO.println s!"{i} {String.intercalate " " (words.map toString)}"
