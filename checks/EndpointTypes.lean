import Lean

open Lean

/-- Compare the declared type of every constant in the imported kernel environment with
Mathlib's RH. This includes definitional aliases. Stronger theorems and propositions that
are only logically equivalent require separate mathematical interpretation. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `CleanPeaches}] {} (leakEnv := true) (level := .private)
  let target := mkConst `RiemannHypothesis
  let mut checked := 0
  let mut hits := #[]
  let mut errors := #[]
  for (n, c) in env.constants.toList do
    match Kernel.isDefEq env {} c.type target with
    | .ok true => hits := hits.push n.toString
    | .ok false => pure ()
    | .error _ => errors := errors.push n.toString
    checked := checked+1
  IO.println <| (Json.mkObj [("declarations_compared",toJson checked),
    ("definitionally_equal_endpoint_types",toJson hits),("comparison_errors",toJson errors)]).compress
  unless errors.isEmpty && hits.toList == ["CleanPeaches.riemannHypothesis"] do
    throw <| IO.userError "inspect all reported extra hits or comparison errors"
