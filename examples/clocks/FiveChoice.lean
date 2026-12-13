/-! Standalone Lean. The inputs describe a partial record.
  lean --run FiveChoice.lean
  lean --run FiveChoice.lean 9
  lean --run FiveChoice.lean 10 1477

The original makes k four-and-one blocks. Its remainder modulo
3^d is 0 or 1, where d bounds extra odd moves. Its value x after
12k steps reads 453 modulo 1024. Optional input x modulo 2048.
-/
namespace FiveChoice

def askAt (k : Nat) := 12*k +
  if k≤4 then 8 else if k≤8 then 10 else if k=9 then 12 else 13

def arrives (k : Nat) (extra : Option Bool) : Option Bool :=
  if k≤8 then some true
  else extra.map fun high => if k=9 then !high else high

def display (k : Nat) (extra : Option Bool) : IO Unit := do
  let limit := askAt k
  let label := match extra with
    | none => "453 mod 1024"
    | some false => "453 mod 2048"
    | some true => "1477 mod 2048"
  let note := match arrives k extra with
    | none => "Open. The next binary digit changes the answer."
    | some true => s!"First qualifying meeting at {limit}."
    | some false =>
      if k=9 then "No by 120. First qualifying meeting at 121."
      else s!"No by {limit}. Later arrivals remain open here."
  IO.println s!"{k} blocks, {label}, through step {limit}. {note}"

end FiveChoice

def main (args : List String) : IO UInt32 := do
  IO.println "Four-and-one repeats, starting remainder 0 or 1 modulo 3^d, d extra odd moves."
  IO.println "The low digits shown are of the value after the repeats."
  if args.isEmpty then
    for k in [3,5,8,9,10] do
      FiveChoice.display k none
      if k≥9 then
        FiveChoice.display k (some false)
        FiveChoice.display k (some true)
    return 0
  if let a :: rest := args then
    if let some k := a.toNat? then
      if k≥3 then
        match rest with
        | [] => FiveChoice.display k none; return 0
        | ["453"] => FiveChoice.display k (some false); return 0
        | ["1477"] => FiveChoice.display k (some true); return 0
        | _ => pure ()
  IO.eprintln "Usage  lean --run FiveChoice.lean blocks [453|1477] with at least three blocks"
  return 2
