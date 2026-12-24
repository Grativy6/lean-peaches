import Lean

/- Inspect the names resolved by importing Main, including private bodies.
   A rule name can be missing from the stored terms even if the simplifier
   needed it while elaborating the source. No declarations are changed. -/
open Lean

private def roots : Array Name := #[
  `riemannHypothesis, `riemannZeta_eq_zero_re, `LFunction_ne_zero_of_half_lt_re,
  `LFunction_eq_zero_re, `LFunction_eq_zero_re_of_isPrimitive]

private def readSet (path : String) : IO (Std.HashSet String) := do
  let lines ← IO.FS.lines path
  unless lines.size > 0 do throw <| IO.userError s!"empty input {path}"
  return lines.foldl (fun s line => s.insert line) {}

private def reachable (edges : Std.HashMap Name (Array Name)) (root : Name) :
    Std.HashSet Name := Id.run do
  let mut seen : Std.HashSet Name := {root}
  let mut todo := #[root]
  let mut i := 0
  while i < todo.size do
    let parent := todo[i]!
    i := i + 1
    for child in edges.getD parent #[] do
      if edges.contains child && !seen.contains child then
        seen := seen.insert child
        todo := todo.push child
  return seen

def main (args : List String) : IO Unit := do
  let [files, rules, clients] := args | throw <| IO.userError "expected modules, rules, consumers"
  let mods ← readSet files
  let targets ← readSet rules
  let receivers ← readSet clients
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Main}] {} (level := .private)
  let mut names : Std.HashSet Name := {}
  let mut users : Std.HashSet Name := {}
  let mut edges : Std.HashMap Name (Array Name) := {}
  for (n, ci) in env.constants do
    let some idx := env.getModuleIdxFor? n | continue
    unless mods.contains env.header.moduleNames[idx]!.toString do continue
    if targets.contains n.toString then
      unless ci.isTheorem do throw <| IO.userError s!"expected theorem {n}"
      names := names.insert n
    if receivers.contains n.toString then users := users.insert n
    let body := (ci.value? (allowOpaque := true)).map Expr.getUsedConstants |>.getD #[]
    edges := edges.insert n body
  unless names.size == targets.size && users.size == receivers.size do
    throw <| IO.userError "one or more rules or consumers missing"
  for (n, _) in edges do
    let some ci := env.find? n | throw <| IO.userError s!"missing {n}"
    for k in ci.getUsedConstantsAsSet do
      if n != k && names.contains k then throw <| IO.userError s!"{n} names {k}"
  IO.println s!"PASS no other reference to the {names.size} rules among {edges.size} local declarations"
  for r in roots do
    let found := reachable edges r
    for n in users do
      unless found.contains n do throw <| IO.userError s!"missing path {r} -> {n}"
    IO.println s!"PASS {r} reaches all {users.size} consumers through bodies"
