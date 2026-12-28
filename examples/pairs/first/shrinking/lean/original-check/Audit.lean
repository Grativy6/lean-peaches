import Lean
import Lean.Replay

/-! Room A, adapted from the Christmas kit checker. Replay the six original
modules carrying fixed_circle and the new bridge over their Mathlib imports. -/
open Lean

def modules : Array Name := #[`Swirl, `Motion, `Budget, `Transport, `Collapse, `Passage, `TwoScales]

def allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let proof ← importModules #[{module := `TwoScales}] {}
  let base ← importModules #[{module := `Mathlib.Analysis.SpecialFunctions.ImproperIntegrals},
    {module := `Mathlib.Tactic}, {module := `Mathlib.Analysis.Calculus.Deriv.MeanValue}] {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut thms : Array Name := #[]
  let generated : Array Name := #[]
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
  -- 4.33's ordinary lookup also consults the elaborator's async index.
  -- Replay returns a raw kernel environment, so inspect its checked constants.
  for (n, _) in decls.toList do
    unless (replayed.toKernelEnv.find? n).isSome do
      throw (IO.userError s!"Declaration was not replayed: {n}")
  IO.println s!"Replayed {decls.size} declarations over the original Mathlib imports."
  let mut seen : Array Name := #[]
  for thm in thms do
    let some (.thmInfo _) := replayed.toKernelEnv.find? thm
      | throw (IO.userError s!"Wrong kind for {thm}")
    let (deps, _) ← (Lean.collectAxioms thm : CoreM (Array Name)).toIO
      {fileName := "<audit>", fileMap := default} {env := replayed}
    for dep in deps do
      unless allowed.contains dep do
        throw (IO.userError s!"Unapproved axiom {dep} in {thm}")
      unless seen.contains dep do seen := seen.push dep
    if !thm.isInternal then IO.println s!"PASS {thm}   {deps}"
  if thms.isEmpty then throw (IO.userError "No theorems found")
  IO.println s!"Checked {thms.size} theorems including generated lemmas. Axioms used: {seen}."
