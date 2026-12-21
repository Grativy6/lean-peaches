import PaceGap
import SeedPrice
import OneBit
import Duration

/- Read the declarations used by the rule and the direct proof.
   A dependency check can catch named inputs. It cannot decide why
   somebody chose an experiment, or rule out equivalent arithmetic. -/
open Lean

private partial def follow (env : Environment) (n : Name) (seen : NameSet) : NameSet := Id.run do
  if seen.contains n then return seen
  let mut found := seen.insert n
  if let some d := env.find? n then
    for child in d.getUsedConstantsAsSet do
      found := follow env child found
  return found

run_cmd do
  let env ← getEnv
  let blocked : List Name :=
    [`Benchmark, `Comparison, `OneSpare, `Deadline, `ArithmeticOnly, `Arithmetic,
      `PaceMeaning, `LeverLabel, `PhaseCost, `StartDate, `RingJob, `NextPrime, `Nat.Prime, `Nat.minFac, `Nat.nextPrime,
      `Nat.primeFactors, `Nat.primeFactorsList, `Nat.factorization, `Nat.factors,
      `Nat.nth, `Prime, `Irreducible, `sorryAx]
  for n in [`Pace.sensitive,`Pace.room,`Pace.accepts,`Pace.optimum,`Pace.visible,
            `PaceTrial.first,`PaceTrial.checked,`PaceGap.seventeen,
            `Lever.registers,`Lever.fire,`Lever.release,`Lever.Runs,
            `PaceSwitch.switch,`PaceSwitch.reacts,`OneBit.payment,`PaceEngine.nineteen,`PaceEngine.freedom,`SeedPrice.scale_17,
            `Duration.universal, `Duration.turn_eighteen, `Duration.turn_nineteen] do
    unless env.contains n do throwError "Missing root {n}"
    let deps := follow env n {}
    for x in deps do
      if blocked.any (·.isPrefixOf x) then throwError "Unexpected dependency {n} → {x}"
    IO.println s!"{n} passed, visited {deps.toList.length} names."

#print Pace.rate
#print Pace.sensitive
#print Pace.room
#print Pace.accepts
#print Pace.optimum
#print Pace.visible
#print PaceTrial.first
#check PaceTrial.checked
#check PaceGap.seventeen
#print Lever.registers
#print Lever.fire
#print Lever.release
#print Lever.Runs
#check PaceEngine.nineteen
#check PaceEngine.freedom
#check SeedPrice.scale_17
#print PaceSwitch.switch
#print PaceSwitch.reacts
#check OneBit.payment
