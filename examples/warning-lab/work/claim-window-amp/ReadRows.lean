import Outcomes
open Window.Amp Window.Warning

def csv (xs : List Nat) := String.intercalate "," (xs.map toString)

def inspectAt (k n : Nat) : IO Unit := do
  let s := (along n k).2
  let t := top k n
  let h := cutoff k n
  IO.println ("case " ++ csv [k,n,t,width k n,s,L k,ratio k n,h,needed k n,exponent k n,
    (answer k n).toNat])
  for a in List.range (h+2) do
    IO.println ("step " ++ csv [a,spacing k n a,states k n a,options k n a s,
      quotePrice k n a,start k n a s,jump k n a] ++ "," ++ toString (shade k a))

def main : IO Unit := do
  for (k,n) in [(7,27),(2,90),(3,23),(16,52),(17,55),(42,137),(16,3136),
    (17,14161),(7,6704088313500305334978617),(137,417)] do inspectAt k n
  for (k,d) in [(2,7),(3,5),(5,9),(7,13),(9,17),(11,21),(13,25),
      (16,33),(17,33),(19,37),(21,41),(23,45),(31,61),(42,48)] do
    IO.println ("list " ++ csv ([k,d,count k d] ++ other k d))
  for (k,b) in [(2,12),(3,11),(7,20),(7,565),(16,44),(17,46),(42,119)] do
    IO.println ("back " ++ csv [k,b,position k b])
  for k in List.range 13 do
    let rows := (List.range 129).filter (fun n => answer k n)
    IO.println ("small " ++ csv (k::rows))
