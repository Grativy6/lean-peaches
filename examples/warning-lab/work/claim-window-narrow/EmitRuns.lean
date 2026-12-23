import Findings
open Window.Narrow

-- Separate executable cross-check. The proof targets live in NarrowAudit.
def csv (xs : List Nat) : String := String.intercalate "," (xs.map toString)

def capture (k d : Nat) : IO Unit := do
  IO.println s!"case {k} {d}"
  let mut w := run k (sample k) 0
  for j in List.range (d+1) do
    IO.println s!"level {j}"
    for c in w.here do
      IO.println s!"cache {c.base} {csv (c.vals.map pack)}"
    if j<d then
      w := Window.Narrow.next k j (sample k) w
  let rows := ledger k d
  IO.println s!"rows {csv rows}"
  IO.println s!"tags {csv (rows.map (fun n => pack (sample k n)))}"
  IO.println s!"hits {csv (solve k d)}"

def main : IO Unit := do
  for (k,d) in [(1,7),(2,6),(3,4),(5,8),(7,12),(8,14),(9,16),(11,20),
                (13,24),(15,28),(16,32),(17,32),(19,36),(21,40),(23,44)] do
    capture k d
