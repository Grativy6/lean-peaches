import CleanPeaches.Translation.GapAnswers
import Lean.Util.CollectAxioms

/-! The fictional exhibit caption. Route 1 uses the minutes (hall, date).
Route 2 uses the photo (hall in use, date). Names are fixed across rooms. -/
namespace Exhibit
open CleanPeaches.Gaps CleanPeaches.Withdrawals

def routes : Log ℕ := {{1,2},{3,4}}

/-- The date of the photo is relevant, but initially insufficient. -/
theorem date_later :
    4 ∈ needed routes {1} ∧ ¬ future routes {1} {4} ∧ future routes {1,3} {4} := by
  unfold future ready
  decide +kernel

/-- Both readers still have an open question. Their combined evidence
can change that answer. Swapping a minutes date for a photo fact cannot. -/
theorem two_readers :
    ¬ ready routes {1} ∧ ¬ ready routes {2} ∧
    ready routes ({1} ∪ {2}) ∧ ¬ ready routes ({1} ∪ {3}) := by
  unfold ready
  decide +kernel

theorem handoff :
    combine routes (needed routes {1}) (needed routes {3}) = {2,4} ∧
    combine routes (needed routes {1}) (needed routes {2}) = ∅ ∧
    needed routes {1} ∩ needed routes {2} = {3,4} := by decide +kernel

theorem answers_alone :
    ¬ ∃ join : Prop → Prop → Prop, ∀ S T,
      join (ready routes S) (ready routes T) ↔ ready routes (S ∪ T) := by
  intro bad
  have small := (verdicts_iff routes).mp bad {1,2} (by decide +kernel)
  exact (by decide : ¬ ({1,2} : Finset ℕ).card ≤ 1) small

theorem possible : ∃ T, ¬ future routes {1} T ∧ future routes {1} ({4} ∪ T) :=
  (possible_change ..).mpr ⟨4,by simp,date_later.1⟩

end Exhibit

open Lean Elab Command in
run_cmd do
  let results := [
    ``CleanPeaches.Gaps.without_loss,
    ``CleanPeaches.Gaps.reduce,
    ``CleanPeaches.Gaps.respond,
    ``CleanPeaches.Gaps.missing,
    ``CleanPeaches.Gaps.by_mask,
    ``CleanPeaches.Gaps.exact_gaps,
    ``CleanPeaches.Gaps.exact_needed,
    ``CleanPeaches.Gaps.receipt,
    ``CleanPeaches.Gaps.necessary,
    ``CleanPeaches.Gaps.monotone,
    ``CleanPeaches.Gaps.pivotal,
    ``CleanPeaches.Gaps.possible_change,
    ``CleanPeaches.Gaps.shrinks,
    ``CleanPeaches.Gaps.represent,
    ``CleanPeaches.Gaps.append,
    ``CleanPeaches.Gaps.combined,
    ``CleanPeaches.Gaps.settled,
    ``CleanPeaches.Gaps.no_route,
    ``CleanPeaches.Gaps.can_finish,
    ``CleanPeaches.Gaps.now_implies_pivotal,
    ``CleanPeaches.Gaps.joint_only,
    ``CleanPeaches.Gaps.verdicts_iff,
    ``CleanPeaches.Gaps.conjunction,
    ``Exhibit.date_later,
    ``Exhibit.two_readers,
    ``Exhibit.handoff,
    ``Exhibit.answers_alone,
    ``Exhibit.possible]
  for claim in results do
    let deps ← collectAxioms claim
    for ax in deps do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{claim} relies on {ax}"
    logInfo m!"{claim} | {deps}"
  logInfo m!"{results.length} named results checked."
