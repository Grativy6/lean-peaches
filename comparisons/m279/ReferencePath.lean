import Lean
import Lean.Util.FoldConsts

open Lean

private def sourceModule (env : Environment) (n : Name) : Name := Id.run do
  let some m := env.getModuleIdxFor? n | return .anonymous
  return env.header.moduleNames[m]!

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Main}] {} (leakEnv := true) (level := .private)
  let entry := `riemannHypothesis
  let goals := #[`New.Floors.IntegralPlace.quadricMeasure_coordinateBox_le,
    `New.Floors.IntegralPlace.lintegral_contentIndex_pow_le]
  let mut parents : Std.HashMap Name Name := ({} : Std.HashMap Name Name).insert entry entry
  let mut found := #[]
  let mut queue := #[entry]
  let mut i := 0
  while i < queue.size && found.size < goals.size do
    let n := queue[i]!
    i := i + 1
    if goals.contains n then found := found.push n
    let some c := env.checked.get.find? n | continue
    let some body := c.value? (allowOpaque := true) | continue
    for child in body.getUsedConstants do
      if parents.contains child then continue
      let m := sourceModule env child
      if m == `Main || (`New).isPrefixOf m || (`Lib).isPrefixOf m || m == `Statements then
        parents := parents.insert child n
        queue := queue.push child
  let mut paths := #[]
  for name in found do
    let mut cur := name
    let mut path := #[]
    repeat
      path := path.push <| Json.mkObj [("declaration", toJson cur.toString),
        ("module", toJson (sourceModule env cur).toString)]
      if cur == entry then break
      cur := parents[cur]!
    paths := paths.push <| Json.mkObj [("target",toJson name.toString),("path", toJson path.reverse)]
  IO.println <| (Json.mkObj [("visited", toJson i),("requested", toJson goals.size),
    ("paths",toJson paths)]).compress
  unless found.size == goals.size do
    throw <| IO.userError "a requested reference path is still missing"
