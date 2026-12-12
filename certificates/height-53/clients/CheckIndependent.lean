import clients.Independent
import Lean

/-! A separate consumer. Verify the two mathematical statements
individually and check the dependencies of the combined theorem. -/
open Lean CleanPeaches

#print RiemannHypothesis
#print CleanPeaches.HeightClient.UpTo
#print CleanPeaches.Independent.Obstruction
#check CleanPeaches.Independent.certificate
#check CleanPeaches.QuotientReturn.rh_of_samples
#check CleanPeaches.PrimeSigns.rh_of_prime_rank
#check CleanPeaches.PrimeSigns.rh_of_prime_flips

example (s : ℂ) (hz : riemannZeta s = 0)
    (hn : ¬ ∃ n : ℕ, s = -2 * ((n:ℂ)+1)) (hs : s ≠ 1) (ht : |s.im| ≤ 53) :
    s.re = 1/2 := HeightFiftyThree.result s hz hn hs ht

example (s : ℂ) (hz : riemannZeta s = 0) (hn : ¬ ∃ n : ℕ, s = -2 * ((n:ℂ)+1)) :
    s.re = 1/2 ∨ (53 < |s.im| ∧ Independent.Obstruction) := Independent.certificate s hz hn

example {C : ℕ} (h : ∀ K : ℕ, ∃ a ≥ K, QuotientReturn.cost a ≤ C*(2*a^2)^2) :
    _root_.RiemannHypothesis := QuotientReturn.rh_of_samples h

example {d : ℕ} (h : ∀ K : ℕ, ∃ H ≥ K, 2^(PrimeSigns.primes H).card ≤ H^d*PrimeSigns.count H) :
    _root_.RiemannHypothesis :=
  PrimeSigns.rh_of_prime_rank (d:=d) (by simpa only [PrimeSigns.Frequent,PrimeSigns.size] using h)

example {C : ℕ} (h : ∀ K : ℕ, ∃ H ≥ K, ∀ p ∈ PrimeSigns.primes H,
    PrimeSigns.gain H (PrimeSigns.primes H) p ≤ (C:ℚ)*H^2) : _root_.RiemannHypothesis :=
  PrimeSigns.rh_of_prime_flips h

namespace CheckIndependent

open TwoReadings QuotientReturn

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem two : adjusted 8 17 = 2822/715 ∧ adjusted 8 18 = 5867/1001 ∧
    calibration 8 = 10173/5005 ∧ raw 16 64 = 5168/5005 ∧ read 8 64 = -1 ∧
    (List.range 8).map (sample 2) = [0,0,-2,-4,0,-3,-2,-1] ∧ cost 2 = 0 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem three : cost 3 = 2 := by decide +kernel

#print axioms two
#print axioms three
#print axioms QuotientReturn.readings
#print axioms QuotientReturn.whole
#print axioms QuotientReturn.rh_of_samples
#print axioms PrimeSigns.rh_of_prime_rank
#print axioms PrimeSigns.rh_of_prime_flips
#print axioms Independent.certificate
#print axioms Independent.rh_of_escape
#print axioms HeightFiftyThree.result
#print axioms HeightFiftyThree.through_53
#print axioms HeightTen.counted
#print axioms PairedLists.counted

def inProject (env : Environment) (decl : Name) : Bool := Id.run do
  let some idx := env.getModuleIdxFor? decl | return false
  let modName := env.header.moduleNames[idx.toNat]!
  return (`clients).isPrefixOf modName || (`CleanPeaches).isPrefixOf modName

run_cmd do
  let root := ``CleanPeaches.Independent.certificate
  let env ← getEnv
  let required := [``Independent.forced, ``HeightFiftyThree.through_53, ``HeightFiftyThree.result,
    ``HeightTen.counted, ``PairedLists.counted, ``HeightTen.fits_primitive,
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
    ``completedRiemannZeta_one_sub, ``riemannZeta_ne_zero_of_one_le_re,
    ``QuotientReturn.rh_of_samples, ``QuotientReturn.whole, ``QuotientReturn.exact_read,
    ``TwoReadings.recover, ``TwoReadings.two_readings, ``SquareReading.rectangle,
    ``SquareGrid.rh_of_grid, ``OneSide.rh_of_cheaper, ``MeanTest.rh_of_area,
    ``PrimeSigns.rare, ``PrimeSigns.rh_of_prime_rank, ``PrimeSigns.energy_upper,
    ``PrimeSigns.all_graphs, ``PrimeSigns.size_limit, ``PrimeSigns.count_kept,
    ``PrimeSigns.prime_forced, ``PrimeSigns.identity, ``PrimeSigns.moment_average,
    ``ParityGraph.split, ``BinaryMatrix.fill, ``HalfReturn.absolute,
    ``SignedTent.transfer, ``WalkScale.fixed_excludes, ``WalkScale.offset]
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

end CheckIndependent
