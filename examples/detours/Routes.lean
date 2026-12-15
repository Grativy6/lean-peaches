import Lean

/-!
The three shared detours. Each has one supplier on both legs. Its first
leg ends while the early exclusion applies. Its last leg ends under the
late exclusion. The same named edge can be removed throughout a query.
-/
namespace Peaches.Routes

inductive Who | alice | ben | cara
  deriving DecidableEq, Repr
open Who

inductive Supply | absent | sole (w : Who) | shared
  deriving DecidableEq, Repr
open Supply

def live (s : Supply) (excluded : Who) : Bool :=
  match s with
  | absent => false
  | sole w => w != excluded
  | shared => true

def detour (early late removed h : Who) : Bool :=
  h != early && h != late && h != removed

def via (early late removed : Who) : Bool :=
  [alice,ben,cara].any (detour early late removed)

/-- Every constant choice leaves a detour, even with one hub blocked. -/
theorem constant (out remove : Who) : via out out remove = true := by
  cases out <;> cases remove <;> decide

/-- Reading the direct edge of a peer. These three queries kill all
detours. Only the sole supplier at the final tick is excluded there. -/
theorem isolated : via ben alice cara = false ∧
    via alice ben cara = false ∧ via alice cara ben = false := by decide

def report (s : Supply) := (live s alice,live s ben,live s cara)

theorem recover (s t : Supply) (h : report s = report t) : s = t := by
  cases s <;> cases t <;> simp_all [report,live]
  all_goals first | (rename_i i j; cases i <;> cases j <;> simp_all) |
    (rename_i i; cases i <;> simp_all)

def ways : Nat := 2^3623 * 4^3431 * 5^705
def ceiling : Nat := 3^135 * 5^9045

/-- The bit lengths of the two displayed integer products. The graph
arguments that supply the counts are given separately in README.md. -/
theorem lengths : 2^12121 < ways ∧ ways ≤ 2^12122 ∧
    2^21215 < ceiling ∧ ceiling ≤ 2^21216 := by decide +kernel

open Lean in
run_cmd do
  for c in [``constant, ``isolated, ``recover, ``lengths] do
    let deps ← collectAxioms c
    for ax in deps do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{c} relies on {ax}"
    logInfo m!"{c} | {deps}"

end Peaches.Routes
