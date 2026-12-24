import Lean

/- Inspect the two proof bodies in the scratch module. The ordinary public
   comparison tool deliberately ignores theorem bodies. -/
open Lean System

private def readAll (f : FilePath) : IO ModuleData := do
  let a ← readModuleDataParts
    #[f, OLeanLevel.server.adjustFileName f, OLeanLevel.private.adjustFileName f]
  let some (d, _) := a.back? | throw <| IO.userError "missing module data"
  return d

private def theoremNamed (d : ModuleData) (suffix : String) : IO TheoremVal := do
  let cs := d.constants.filter fun c => c.name.toString.endsWith ("." ++ suffix)
  let #[.thmInfo t] := cs | throw <| IO.userError s!"ambiguous or absent theorem {suffix}"
  return t

private def walk (root file : FilePath) : IO Unit := do
  let src ← IO.ofExcept <| Json.parse (← IO.FS.readFile file)
  let steps ← IO.ofExcept <| (src.getObjVal? "path").bind Json.getArr?
  unless steps.size == 24 do throw <| IO.userError "unexpected route length"
  for i in [:23] do
    let m ← IO.ofExcept <| steps[i]!.getObjValAs? String "module"
    let parent ← IO.ofExcept <| steps[i]!.getObjValAs? String "declaration"
    let child ← IO.ofExcept <| steps[i+1]!.getObjValAs? String "declaration"
    let d ← readAll (root / (m.replace "." "/" ++ ".olean"))
    let some c := d.constants.find? (fun c => c.name.toString == parent)
      | throw <| IO.userError s!"missing {parent}"
    let some b := c.value? (allowOpaque := true)
      | throw <| IO.userError s!"missing body {parent}"
    unless b.getUsedConstants.any (fun n => n.toString == child) do
      throw <| IO.userError s!"no body edge from {parent} to {child}"
  IO.println "PASS 23 original community body references on the recorded route"

def main (args : List String) : IO Unit := do
  let [base, trial, root, file] := args | throw <| IO.userError "missing paths"
  walk root file
  let a ← readAll base
  let b ← readAll trial
  let box := "flatChart_hyperbolicGram_add_shift_mem_coordinateBox_iff"
  let fibre := "lintegral_boxQuadricFibre_add_eq"
  let bound := "lintegral_quadricFibre_coordinateBox_le"
  let original ← theoremNamed a box
  let changed ← theoremNamed b box
  let middle ← theoremNamed b fibre
  let receiver ← theoremNamed b bound
  let oldReceiver ← theoremNamed a bound
  let row := `CleanPeaches.row_implication
  if original.value.getUsedConstants.contains row then
    throw <| IO.userError "unexpected original row reference"
  unless changed.value.getUsedConstants.contains row &&
      middle.value.getUsedConstants.contains changed.name &&
      receiver.value.getUsedConstants.contains middle.name do
    throw <| IO.userError "missing body edge"
  unless oldReceiver.type == receiver.type && oldReceiver.levelParams == receiver.levelParams do
    throw <| IO.userError "receiver type changed"
  IO.println "PASS original box proof has no direct CleanPeaches.row_implication reference"
  IO.println s!"PASS {bound} -> {fibre} -> {box} -> {row}"
  IO.println "PASS receiving bound has the same type"
