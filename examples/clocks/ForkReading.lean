/-! Standalone Lean, no imports. From x = 2048m + 453 after k
four-and-one blocks, read the four low bits of m, high bit first.
Each question mark stands for an unreported bit.

  lean --run ForkReading.lean 10 '??0?'
  lean --run ForkReading.lean 10 '??1?'
  lean --run ForkReading.lean 14 '1110'
-/
namespace ForkReading

abbrev View := List (Option Bool)

def observe (view : View) (m : Nat) : View :=
  view.zipWith (fun flag i => flag.map fun _ => (m%16).testBit i) [3,2,1,0]

def result (k m : Nat) : Option Nat :=
  if k≤11 && m%4==2 then some 14
  else if (k==10 && m%8==3) || (12≤k && k≤14 && m%16==14) then some 16
  else none

def answers (k : Nat) (view : View) : List (Option Nat) :=
  (((List.range 16).filter fun m => observe view m == view).map (result k)).eraseDups

def parse (s : String) : Option View := do
  guard (s.length == 4)
  s.toList.mapM fun c => match c with
    | '0' => some (some false)
    | '1' => some (some true)
    | '?' => some none
    | _   => none

def describe (k : Nat) : Option Nat → String
  | none => s!"no qualifying meeting by step {12*k+16}"
  | some t => s!"first qualifying meeting at step {12*k+t}"

def showReading (k : Nat) (s : String) : IO UInt32 := do
  let some v := parse s | return 2
  if k < 10 then return 2
  let options := answers k v
  if options.isEmpty then return 2
  let status := if options.length == 1 then "Settled" else "Open"
  IO.println s!"{k} blocks, m ends in {s}. {status} — {String.intercalate " or " (options.map (describe k))}."
  return 0

end ForkReading

def main (args : List String) : IO UInt32 := do
  IO.println "After 12k steps, x = 2048m + 453. The start is 0 or 1 modulo 3^d, allowing d extra odd moves."
  if args.isEmpty then
    for (k,s) in [(10,"????"), (10,"??0?"), (10,"??1?"), (11,"??1?"), (12,"?110"), (14,"1110"), (15,"????")] do
      let code ← ForkReading.showReading k s
      if code != 0 then return code
    return 0
  if let [b,view] := args then
    if let some k := b.toNat? then
      let code ← ForkReading.showReading k view
      if code == 0 then return 0
  IO.eprintln "Usage  lean --run ForkReading.lean BLOCKS '????'   (at least ten blocks, four digits from 0 1 ?)"
  return 2
