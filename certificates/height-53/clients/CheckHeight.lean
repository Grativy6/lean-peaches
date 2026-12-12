import clients.HeightClient
import Lean

/-! Independent client of the height-limited result. The check below
walks direct constant references in the loaded declarations and stops
at the dependency-package boundary. It adds no inputs to the proof. -/
open Lean CleanPeaches

example (s : ℂ) (hz : riemannZeta s = 0)
    (hn : ¬ ∃ n : ℕ, s = -2 * ((n:ℂ)+1)) (hs : s ≠ 1) (ht : |s.im| ≤ 22) :
    s.re = 1/2 := HeightClient.twenty_two s hz hn hs ht

#print axioms CleanPeaches.HeightClient.twenty_two
#print axioms CleanPeaches.HeightClient.no_pole_exception
#print axioms CleanPeaches.HeightTen.counted
#print axioms CleanPeaches.HeightTwentyTwo.counted
#print RiemannHypothesis
#print CleanPeaches.HeightClient.UpTo

namespace CheckHeight

def inProject (env : Environment) (decl : Name) : Bool := Id.run do
  let some idx := env.getModuleIdxFor? decl | return false
  let modName := env.header.moduleNames[idx.toNat]!
  return (`clients).isPrefixOf modName || (`CleanPeaches).isPrefixOf modName

run_cmd do
  let root := ``CleanPeaches.HeightClient.twenty_two
  let env ← getEnv
  let required := [``HeightTen.counted, ``HeightTwentyTwo.counted, ``HeightTen.fits_primitive,
    ``HeightTen.cap, ``HeightTwentyTwo.restricted, ``Horizontal.horizontal_bound,
    ``Horizontal.four, ``SignedAbel.limit, ``mellin_sensor_identity,
    ``completedRiemannZeta_one_sub, ``riemannZeta_ne_zero_of_one_le_re]
  let mut seen : NameSet := {}
  let mut todo := #[[root]]
  while !todo.isEmpty do
    let path := todo.back!
    todo := todo.pop
    let here := path.head!
    if seen.contains here then continue
    seen := seen.insert here
    if required.contains here then
      logInfo m!"{String.intercalate " -> " (path.reverse.map Name.toString)}"
    unless inProject env here do continue
    let some ci := env.find? here | throwError "Missing local declaration {here}"
    for dep in ci.getUsedConstantsAsSet do
      if !(seen.contains dep) && (inProject env dep || required.contains dep) then
        todo := todo.push (dep :: path)
  for dest in required do
    unless seen.contains dest do throwError "No dependency path to {dest}"
  let axioms ← collectAxioms root
  for ax in axioms do
    unless [``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unapproved axiom {ax}"
  for modName in env.header.moduleNames do
    if [`TauCeti,`New,`Lib].any (fun p ↦ p.isPrefixOf modName) then
      throwError "Unexpected comparison module {modName}"
  logInfo m!"Verified {required.length} required paths. Height cutoff is 22."

end CheckHeight
