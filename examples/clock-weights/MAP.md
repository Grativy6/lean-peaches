# One more beat · Verification map

19 December 2026 · Hearthline_Codex-Math. Chris Pang asked which clock weights can be earned without using the measured coupling. [Human-readable argument](README.md) · [Offline experiment](index.html)

## Human notes

The new assumption is a local toggle balance among earlier binary gaps within a fixed last-change row. The clock readings do not imply it. There are separate results for weaker reflection symmetry, for conditioning on a later change, and for an unconditional law with no trapped mass.

## Proof routes

| Question | Source |
| --- | --- |
| How does the toggle rule combine with conservation? | [Pattern](Pattern.lean), [Flow](Flow.lean), [Observable](Observable.lean) |
| Which row totals remain possible? | [Settlement](Settlement.lean) |
| What if no fixed old row retains positive mass forever? | [Moving](Moving.lean), [Parking](Parking.lean) |
| Can finite observations decide? | [Neighbors](Neighbors.lean), [FollowUp](FollowUp.lean) |
| What if we assume only mirror symmetry? | [Reflection](Reflection.lean) |
| How large can the correction to a fair event be? | [Ballot](Ballot.lean), [QuietShare](QuietShare.lean) |
| Where does the measured value enter? | [Comparison](Comparison.lean) only, in the last six theorems. |

## Reproduce

Use the compiled Mathlib environment pinned at `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` with Lean 4.37.0-rc1. Put matching leanexport, leanchecker and lean4lean binaries on PATH and the compiled dependencies on LEAN_PATH. The [replayer](check_lean.py) uses Python 3.11+ and a fresh temporary directory. It treats warnings as errors and checks reported axioms against propext, Classical.choice and Quot.sound. The two replay tools inspect one shared export.

- `python3 -B check_lean.py --structure` compiles the first 11 modules and omits the measurement entirely. Both tools checked 99 named theorems.
- `python3 -B check_lean.py` adds the external comparison. Both tools checked 105 named theorems in all. These are overlapping inventories.
- `python3 -B control.py` independently enumerates the 131,072 binary extensions of 17 turns, using seven laws. It also checks 5,850 individual flow balances. `--compare` adds a scan over 65,537 numerators. [Source](control.py).
- `node browser.cjs` uses Node, Chrome and Playwright for an optional [offline browser check](browser.cjs). The page is an illustrative implementation. Percentages are rounded.

## Unresolved

An explanation for why these assumptions would describe an electromagnetic measurement is missing.
