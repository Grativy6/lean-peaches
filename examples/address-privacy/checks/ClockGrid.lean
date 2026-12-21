import PacketCost

/- Exports the addresses for the two orders of agreement 452.
   The input here is the pair of legal clock values. The Python
   control reconstructs that pair from whole messages instead. -/
def main : IO Unit := do
  let s := Binning.second
  let b := Binning.first
  for r in List.range 17 do
    for f in List.range (r+1) do
      if r=0 ∨ 0<f then
        let row := [Triangle.rank r f,r,f,s.site r 13,s.site f 13,
          b.site r 13,b.site f 13,Photographs.joined r f,Photographs.quiet r f]
        IO.println (String.intercalate "," (row.map toString))
