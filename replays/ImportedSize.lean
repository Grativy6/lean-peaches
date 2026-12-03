import Lean
open Lean
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `CleanPeaches}] {} (leakEnv := true) (level := .private)
  IO.println <| (Json.mkObj [("declarations",toJson env.constants.toList.length),
    ("modules",toJson env.header.moduleNames.size),("headline",toJson (env.contains `CleanPeaches.riemannHypothesis))]).compress
