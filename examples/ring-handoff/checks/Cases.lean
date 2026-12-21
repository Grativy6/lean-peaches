import EarliestView

/- Compare the actual Lean program on the supplied chronological
   words. Each word ends with a change. Addresses in the receipt are
   zero based with the terminal gap at address zero. -/
namespace HandoffSample
open RingJob Selection Origin

def row {h : ℕ} (w : Word h) [NeZero h] : String :=
  let ties := ((List.finRange h).filter fun i => decide (i∈marks w)).map Fin.val
  let chosen := if ties.length=1 then toString (pick w).val else "-"
  let ends := String.intercalate "," (ties.map toString)
  s!"{changes w}|{chosen}|{ends}"

def inspect (s : String) : IO Unit := do
  let xs := s.toList.toArray
  if h : 0<xs.size then
    let _ : NeZero xs.size := ⟨Nat.ne_of_gt h⟩
    let word : Word xs.size := fun i => xs[(i.val+xs.size-1)%xs.size]'(Nat.mod_lt _ h)=='1'
    IO.println (s ++ "|" ++ row word)
  else
    throw (IO.userError "Expected a non-empty ring")

end HandoffSample

def main (args : List String) : IO Unit := do
  match args with
  | [path] => (← IO.FS.lines path).forM HandoffSample.inspect
  | _ => throw (IO.userError "Expected one file of chronological bit patterns")
