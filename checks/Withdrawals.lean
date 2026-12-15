import CleanPeaches.Translation.IntervalThreshold
import CleanPeaches.Translation.WithdrawalPrice
import CleanPeaches.Translation.OneWithdrawal
import CleanPeaches.Translation.WithdrawalMerge
import Lean

/-! Transitive axiom audit for finite lists and withdrawal budgets. -/
open Lean Elab Command in
run_cmd do
  let results := [
    ``CleanPeaches.Withdrawals.hit,
    ``CleanPeaches.Withdrawals.yes_iff,
    ``CleanPeaches.Withdrawals.mono,
    ``CleanPeaches.Withdrawals.fixed,
    ``CleanPeaches.Withdrawals.enough,
    ``CleanPeaches.Withdrawals.recover,
    ``CleanPeaches.Withdrawals.exact_list,
    ``CleanPeaches.Withdrawals.idempotent,
    ``CleanPeaches.Withdrawals.reads_all,
    ``CleanPeaches.Withdrawals.test_subset,
    ``CleanPeaches.Withdrawals.sufficient,
    ``CleanPeaches.Withdrawals.obstruction,
    ``CleanPeaches.Withdrawals.recovers_iff,
    ``CleanPeaches.Withdrawals.original,
    ``CleanPeaches.Withdrawals.criterion,
    ``CleanPeaches.Withdrawals.usable,
    ``CleanPeaches.Withdrawals.profile_eq,
    ``CleanPeaches.Withdrawals.alphabet,
    ``CleanPeaches.Withdrawals.bit_price,
    ``CleanPeaches.Withdrawals.Line.twice,
    ``CleanPeaches.Withdrawals.Line.step,
    ``CleanPeaches.Withdrawals.Line.pairs_card,
    ``CleanPeaches.Withdrawals.Line.count,
    ``CleanPeaches.Withdrawals.Line.interval_iff,
    ``CleanPeaches.Withdrawals.Line.max_count,
    ``CleanPeaches.Withdrawals.Line.inside_count,
    ``CleanPeaches.Withdrawals.Line.split_sum,
    ``CleanPeaches.Withdrawals.Line.hole,
    ``CleanPeaches.Withdrawals.Line.within,
    ``CleanPeaches.Withdrawals.Line.fill_with_hole,
    ``CleanPeaches.Withdrawals.Line.upper,
    ``CleanPeaches.Withdrawals.Line.lower,
    ``CleanPeaches.Withdrawals.Line.threshold,
    ``CleanPeaches.Withdrawals.Line.four_links,
    ``CleanPeaches.Withdrawals.minimal_iff,
    ``CleanPeaches.Withdrawals.one_below,
    ``CleanPeaches.Withdrawals.inner_minimal,
    ``CleanPeaches.Withdrawals.decompose,
    ``CleanPeaches.Withdrawals.assemble,
    ``CleanPeaches.Withdrawals.yes_union,
    ``CleanPeaches.Withdrawals.combine,
    ``CleanPeaches.Withdrawals.combine_left,
    ``CleanPeaches.Withdrawals.merge_assoc,
    ``CleanPeaches.Withdrawals.merge_comm,
    ``CleanPeaches.Withdrawals.merge_self,
    ``CleanPeaches.Withdrawals.lose_links,
    ``CleanPeaches.Withdrawals.after,
    ``CleanPeaches.Withdrawals.remaining,
    ``CleanPeaches.Withdrawals.same_one,
    ``CleanPeaches.Withdrawals.not_two]
  for claim in results do
    let deps ← collectAxioms claim
    for ax in deps do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{claim} relies on {ax}"
    logInfo m!"{claim} | {deps}"
  logInfo m!"{results.length} named results checked."
