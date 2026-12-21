import PaceSwitch

/- Exercise the compiled Boolean switch. Full is a synthetic list
   supplied to this control only. Upstream code may supply any
   faithful enumeration of the occupied positive-count readings. -/
open PaceSwitch

def main : IO Unit := do
  for j in List.range 100 do
    if 1 ≤ j then
      let table := full j
      let forward := switch true table
      let permuted := switch true (table.reverse ++ table)
      let unmarked := switch false table
      IO.println s!"{j},{peak table},{forward},{permuted},{unmarked}"
