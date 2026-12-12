import clients.HeightFiftyThree
import Lean

/-! Independent client of the height-limited result. The check below
walks direct constant references in the loaded declarations and stops
at the dependency-package boundary. It adds no inputs to the proof. -/
open Lean CleanPeaches

#check CleanPeaches.HeightFiftyThree.through_53
#check CleanPeaches.PeriodTail.bound
#print CleanPeaches.HeightFiftyThree.boundQ

example (s : ℂ) (hz : riemannZeta s = 0)
    (hn : ¬ ∃ n : ℕ, s = -2 * ((n:ℂ)+1)) (hs : s ≠ 1) (ht : |s.im| ≤ 53) :
    s.re = 1/2 := HeightFiftyThree.result s hz hn hs ht

#print axioms CleanPeaches.HeightFiftyThree.result
#print axioms CleanPeaches.HeightFiftyThree.through_53
#print axioms CleanPeaches.HeightTen.counted
#print axioms CleanPeaches.PairedLists.counted
#print axioms CleanPeaches.GroupWitness.base_pass
#print axioms CleanPeaches.GroupWitness.extra_pass
#print axioms CleanPeaches.HeightFiftyThree.next_fails
#print axioms CleanPeaches.SecondRow.rh_of_pairs
#print RiemannHypothesis
#print CleanPeaches.HeightClient.UpTo

namespace CheckFiftyThree

def inProject (env : Environment) (decl : Name) : Bool := Id.run do
  let some idx := env.getModuleIdxFor? decl | return false
  let modName := env.header.moduleNames[idx.toNat]!
  return (`clients).isPrefixOf modName || (`CleanPeaches).isPrefixOf modName

run_cmd do
  let root := ``CleanPeaches.HeightFiftyThree.result
  let env ← getEnv
  let required := [``HeightTen.counted, ``PairedLists.counted, ``HeightTen.fits_primitive,
    ``PairedLists.normalized, ``HeightFiftyThree.paid, ``PeriodTail.certify,
    ``PeriodTail.lower, ``HeightCertificate.upTo_of_right, ``HeightCertificate.product,
    ``SecondRow.Lists.witness, ``SecondRow.Lists.adjusted, ``ListRow.Data.row,
    ``GroupWitness.base_pass, ``GroupWitness.extra_pass, ``PeriodGroups.enclose,
    ``PeriodGroups.permuted, ``PeriodGroups.Group.total, ``PeriodGroups.Group.complete,
    ``PeriodTail.step, ``PeriodTail.tail, ``PeriodTail.cost, ``PeriodTail.bound,
    ``SecondRow.Lists.bend_upper, ``SecondRow.Lists.charge_le, ``SecondRow.Lists.tick_upper,
    ``SecondRow.Pair.demand, ``SecondRow.Pair.measured, ``SecondRow.Pair.tail,
    ``SecondRow.cell, ``SecondRow.estimate, ``Horizontal.sharp_separated, ``Horizontal.product_ratio,
    ``MovingScale.companion, ``SignedAbel.limit, ``mellin_sensor_identity,
    ``completedRiemannZeta_one_sub, ``riemannZeta_ne_zero_of_one_le_re]
  let blocks := (List.range 48).map fun n ↦ Name.str `CleanPeaches.PairedLists s!"b{n}"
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
  for dest in required ++ blocks do
    unless seen.contains dest do throwError "No dependency path to {dest}"
  let axioms ← collectAxioms root
  for ax in axioms do
    unless [``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unapproved axiom {ax}"
  if seen.contains `CleanPeaches.HeightThirtyFive.result || seen.contains `CleanPeaches.HeightFifty.result then
    throwError "Unexpected use of earlier height result"
  for modName in env.header.moduleNames do
    if [`TauCeti,`New,`Lib].any (fun p ↦ p.isPrefixOf modName) then
      throwError "Unexpected comparison module {modName}"
  logInfo m!"Verified {required.length} required paths and {blocks.length} blocks. Height cutoff is 53."

end CheckFiftyThree
