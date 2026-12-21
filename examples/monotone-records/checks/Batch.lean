import Desk

/- Standalone comparison driver. Zero-based addresses. The last
   field lists choices for labels 0,1,2. A dash marks an illegal
   request or a state without a universal writer. -/
namespace Replay

def sample (L : List Nat) (s : Bool) (J : Nat) : String := Id.run do
  let p := Desk.prepare L s J
  let marks := Backward.fetch false 0 p.marks
  let r := Desk.next L s J p
  let pass := if L.isEmpty || marks 0 then "Y" else "N"
  let mut policy := #[]
  let mut status := ""
  for i in List.range L.length do
    let ready := marks i
    status := status ++ if ready then "1" else "0"
    for a in [0,1,2] do
      if ready && !(Backward.choices L s J i a).isEmpty then
        policy := policy.push (toString (r i a))
      else
        policy := policy.push "-"
  return pass ++ "|" ++ status ++ "|" ++ String.intercalate "," policy.toList

def answer (line : String) : IO Unit := do
  match line.splitOn "|" with
  | [word,mode,dist] =>
    let L := word.toList.map fun c => c.toNat-'0'.toNat
    let text := sample L (mode="1") dist.toNat!
    IO.println (line ++ "|" ++ text)
  | _ => throw (IO.userError "expected track|frozen|stride")

end Replay

def main (args : List String) : IO Unit := do
  match args with
  | [path] => (← IO.FS.lines path).forM Replay.answer
  | _ => throw (IO.userError "give the case file as argument")
