import Stopping
open Window.Narrow

def csv (xs : List Nat) : String := String.intercalate "," (xs.map toString)

def main : IO Unit := do
  for (k,limit) in [(1,7),(2,6),(3,4),(5,8),(7,12),(8,14),(9,16),(11,20),
                      (13,24),(15,28),(16,32),(17,32),(19,36),(21,40),(23,44)] do
    let d := limit-k.log2
    let N := slots k
    let tail := extras k d N
    IO.println s!"case {k} {d} {N}"
    IO.println s!"rows {csv (closedLedger k d N)}"
    IO.println s!"flags {csv (tail.map (fun n => (bell k n).toNat))}"
    IO.println s!"hits {csv (inside k d N)}"
