import ThreeClocks

/- Independent executable output, outside DelayAudit. Each triple is
   address, normalized degree, and first offset of a depth change. -/
open Window.Delay

def csv (xs : List Nat) := String.intercalate "," (xs.map toString)

def caseRun (k L : Nat) : IO Unit := do
  IO.println s!"case {k} {L}"
  let mut layer := [0]
  for d in List.range L do
    if d>0 then
      layer := (Window.Narrow.splitAt (d-1) layer).filter (fun r => 0<weight k d r)
    let vals := layer.map fun r => csv [r,weight k d r,delay k d r]
    IO.println s!"depth {d} {String.intercalate " " vals}"
  IO.println s!"plan {csv (plan k L)}"
  if 3≤k && k%2==1 then
    IO.println s!"possible {csv (shortlist k)}"
    IO.println s!"hits {csv (winners k [])}"

def main : IO Unit := do
  for (k,L) in [(1,8),(2,7),(3,5),(5,9),(7,13),(9,17),(11,21),(13,25),
                (15,29),(16,33),(17,33),(19,37),(21,41),(23,45),(46,10)] do
    caseRun k L
  IO.println s!"final {csv (ask 17 three)}"
  IO.println s!"independent {csv (remains 17 eighteen 12252240)}"
