import PrimeTest
import Lean.Util.CollectAxioms

/-! An axiom audit of the chapter's named results. -/
open Lean in
run_cmd do
  let results := [
    ``CleanPeaches.Residue.gap_iff,
    ``CleanPeaches.Residue.meaning,
    ``CleanPeaches.Residue.agreement,
    ``CleanPeaches.Residue.empty,
    ``CleanPeaches.Residue.no_rows,
    ``CleanPeaches.Residue.agrees_iff,
    ``CleanPeaches.Residue.correct,
    ``CleanPeaches.Residue.complete,
    ``CleanPeaches.Residue.pack,
    ``CleanPeaches.Residue.all_moduli,
    ``CleanPeaches.Residue.ext,
    ``CleanPeaches.Residue.passes_merge,
    ``CleanPeaches.Residue.passes_collect,
    ``CleanPeaches.Residue.raw,
    ``CleanPeaches.Residue.test,
    ``CleanPeaches.Residue.self,
    ``CleanPeaches.Residue.move,
    ``CleanPeaches.Residue.local_rule,
    ``CleanPeaches.Residue.step,
    ``CleanPeaches.Residue.future,
    ``CleanPeaches.Residue.union,
    ``CleanPeaches.Residue.change_iff,
    ``CleanPeaches.Residue.first_bad,
    ``CleanPeaches.Residue.indispensable,
    ``CleanPeaches.Residue.right_size,
    ``CleanPeaches.Residue.compact_ok,
    ``CleanPeaches.Residue.minimal,
    ``CleanPeaches.Residue.finish_test,
    ``CleanPeaches.Residue.stopping,
    ``CleanPeaches.Residue.future_iff,
    ``CleanPeaches.Residue.source,
    ``CleanPeaches.Residue.pack_future,
    ``CleanPeaches.Residue.minimum,
    ``PrimeWorkshop.NextPower.remove,
    ``PrimeWorkshop.NextPower.restore,
    ``PrimeWorkshop.NextPower.missing_prime,
    ``PrimeWorkshop.NextPower.own,
    ``PrimeWorkshop.NextPower.others,
    ``PrimeWorkshop.NextPower.anchors,
    ``PrimeWorkshop.NextPower.through,
    ``PrimeWorkshop.NextPower.every,
    ``PrimeWorkshop.NextPower.two_needed,
    ``PrimeWorkshop.NextPower.jump,
    ``PrimeWorkshop.Shape.two,
    ``PrimeWorkshop.Shape.translated_pairs,
    ``PrimeWorkshop.Shape.steps,
    ``PrimeWorkshop.Shape.turns,
    ``PrimeWorkshop.Shape.uphill,
    ``PrimeWorkshop.Shape.necessity,
    ``PrimeWorkshop.Shape.cycle,
    ``PrimeWorkshop.Shape.classification,
    ``PrimeWorkshop.PrimeTest.contrast,
    ``PrimeWorkshop.PrimeTest.detects,
    ``PrimeWorkshop.PrimeTest.earliest,
    ``PrimeWorkshop.PrimeTest.generate,
    ``PrimeWorkshop.PrimeTest.transform,
    ``PrimeWorkshop.PrimeTest.wave_safe,
    ``PrimeWorkshop.PrimeTest.square_loses,
    ``PrimeWorkshop.PrimeTest.depth_example,
    ``PrimeWorkshop.PrimeTest.hidden68]
  for c in results do
    let deps ← collectAxioms c
    for ax in deps do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{c} relies on {ax}"
    logInfo m!"{c} | {deps}"
  logInfo m!"{results.length} named results checked."
