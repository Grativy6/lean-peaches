import Lean
import Lean.Replay

/-! Adapted by Room A from the #033 checker. Run with Lean 4.24.0.
Load the package and replay its safe declarations into a fresh Init and Std environment.
Inspect axiom dependencies of every theorem in the proof module, including
private and automatically generated lemmas. -/
open Lean

def modules : Array Name := #[`BreakIt, `SixBeats, `PrimeRhythm, `ThirdRow]

def allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let proof ← importModules #[{module := `ThirdRow}] {}
  let base ← importModules #[{module := `Init}, {module := `Std}] {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut thms : Array Name := #[]
  let generated := #[`SixBeats.count._unsafe_rec, `PrimeRhythm.tally._unsafe_rec,
                     `PrimeRhythm.voice._unsafe_rec]
  let mut helpers : Array Name := #[]
  for mod in modules do
    let some i := proof.getModuleIdx? mod | throw (IO.userError s!"Missing module {mod}")
    let data := proof.header.moduleData[i.toNat]!
    IO.println s!"{mod}   {data.constants.size} declarations"
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial then
        unless generated.contains ci.name do
          throw (IO.userError s!"Unexpected unsafe or partial constant {ci.name}")
        helpers := helpers.push ci.name
        continue
      if let .axiomInfo _ := ci then
        throw (IO.userError s!"New axiom {ci.name}")
      decls := decls.insert ci.name ci
      if let .thmInfo _ := ci then thms := thms.push ci.name
  unless helpers.size == generated.size do
    throw (IO.userError "Compiler helper inventory changed")
  IO.println s!"Excluded generated runtime helpers: {helpers}"
  let replayed ← Lean.Environment.replay decls base
  IO.println s!"Replayed {decls.size} declarations over Init and Std."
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
