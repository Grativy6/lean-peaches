import ControlsSettle
open Window.Settling Window.Census Window.Cover

def main : IO Unit := do
  for k in [1:65] do
    match k with
    | 0 => pure ()
    | i+1 =>
      match resolve (i+1) 0 (Nat.succ_pos i) with
      | .steady b c => IO.println s!"zero {k} {b} {c}"
      | .growing _ => IO.println s!"zero {k} growing"
  for y in [0,1,2,8,17,42,122,378,648] do
    match resolve 3 y (by decide) with
    | .steady b c => IO.println s!"integer {y} {b} {c}"
    | .growing _ => IO.println s!"integer {y} growing"
  for b in [1:41] do
    let x := signal b
    let z := mirror b
    IO.println s!"stream {b} {x} {z} {now 3 b x} {now 3 b z} {now 3 b 378}"
