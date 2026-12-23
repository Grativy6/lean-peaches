import FindAll

/- Wider calculations, kept outside the proof inventory.
   Output one line per odd limit. The middle field gives the new cutoff. -/
open Window.Samples Window.Block

def main : IO Unit := do
  for i in [1:129] do
    IO.println s!"{2*i+1} {stop i} {later i}"
