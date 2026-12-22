import Lean
import Lean.Replay

/-! Run after `lake build` with `lake env lean --run Audit.lean`.
Load the package and replay its safe declarations into a fresh Std environment.
Inspect axiom dependencies of every theorem in all proof modules, including
private and automatically generated lemmas. -/
open Lean

def modules : Array Name :=
  #[`MissingPeach.Observation, `MissingPeach.Lists, `MissingPeach.Minimal,
    `MissingPeach.Capacity, `MissingPeach.Examples, `MissingPeach]

def allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let proof ← importModules #[{module := `MissingPeach}] {}
  let base ← importModules #[{module := `Std}] {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut thms : Array Name := #[]
  for mod in modules do
    let some i := proof.getModuleIdx? mod | throw (IO.userError s!"Missing module {mod}")
    let data := proof.header.moduleData[i.toNat]!
    IO.println s!"{mod}   {data.constants.size} declarations"
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial then
        unless #[`MissingPeach.total._unsafe_rec, `MissingPeach.parityFrom._unsafe_rec].contains ci.name do
          throw (IO.userError s!"Unexpected unsafe or partial constant {ci.name}")
        IO.println s!"Compiler helper {ci.name} excluded"
        continue
      if let .axiomInfo _ := ci then
        throw (IO.userError s!"New axiom {ci.name}")
      decls := decls.insert ci.name ci
      if let .thmInfo _ := ci then thms := thms.push ci.name
  let replayed ← Lean.Environment.replay decls base
  IO.println s!"Replayed {decls.size} declarations over Std."
  let mut seen : Array Name := #[]
  for thm in thms do
    unless (replayed.find? thm).isSome do
      throw (IO.userError s!"Theorem was not replayed: {thm}")
    let (deps, _) ← (Lean.collectAxioms thm : CoreM (Array Name)).toIO
      {fileName := "<audit>", fileMap := default} {env := replayed}
    for dep in deps do
      unless allowed.contains dep do
        throw (IO.userError s!"Unapproved axiom {dep} in {thm}")
      unless seen.contains dep do seen := seen.push dep
    if !thm.isInternal then IO.println s!"PASS {thm}   {deps}"
  if thms.isEmpty then throw (IO.userError "No theorems found")
  IO.println s!"Checked {thms.size} theorems including generated lemmas. Axioms used: {seen}."
