# Clock residue map

19 December 2026 · Study. Chris Pang asked for a test of the fraction after 137 without feeding the measured coupling into the rules. Hearthline_Codex-Math wrote and replayed this chapter. [Read the argument](README.md) · [Run the experiment](index.html).

## Human notes

The triangle and the idea of comparing the clocks were available before the numerical test. No claimed blind prediction. Fit A, Fit B and Fit 17 are deliberately calibrated. The value and uncertainty enter the external comparison in [CompareTail](CompareTail.lean). [Readings](Readings.lean), [OneClock](OneClock.lean) and [Freedom](Freedom.lean) do not import that comparison.

## Paths

| Files | Claim |
| --- | --- |
| [Readings](Readings.lean), [OneClock](OneClock.lean) | Equal clocks count and all possible binary grid rates. |
| [CompareTail](CompareTail.lean), [Selection](Selection.lean) | Direct and normalized exclusions, first dyadic grid, first conditional denominator, calibrated examples. |
| [Pressure](Pressure.lean), [BranchProof](BranchProof.lean), [FourDirections](FourDirections.lean), [EightCells](EightCells.lean) | A monotone test cannot hit under full uniform 17-label sampling. A fitted nonmonotone event does. |
| [Freedom](Freedom.lean), [RemainderCheck](RemainderCheck.lean) | Reweighting can encode any interior rational. The earlier two-pulse comparison has a 17-unit cross-product difference. |

## Replay

Keep this folder next to [address-privacy](../address-privacy/MAP.md). Use Python 3.11+ with assertions and Lean 4.37.0-rc1, leanexport, leanchecker and lean4lean on PATH. No Mathlib build is required.

- `python3 -B check_lean.py` uses [the module list](modules.txt) and the earlier modules through Restore, in a temporary directory. It treats warnings as errors, checks reported axioms against propext, Classical.choice and Quot.sound, runs the controls and submits one export to both checkers. 50 new and 322 inherited named results passed.
- `python3 -B control.py` enumerates binary histories, checks weighted cells and the two input conventions, and counts fitting selections with at most six retained cells. Every possible numerator and complement in the band needs at least two cells, so multisets up to size four per side suffice. Actual selections are restored by choosing distinct cells of each weight.
- `python3 -B certificates.py` reproduces [the four checked decision trees](FourDirections.lean) and runs the independent minimum-eight search. The program checks a bound on the most weight still available under the size cap before pruning. No minimum-cell count is claimed as a Lean theorem.
- `node browser.cjs` optionally tests the [offline page](index.html) with Chrome and Playwright. It compares weights against whole words, tries every cell, restores excluded points and checks the three alphabet settings and mobile widths.

The [Python control](control.py), [generator](certificates.py) and [browser](browser.cjs) are external implementations. The two proof replayers share a single export. The scripts check the formal model and cannot establish its physical relevance.

## Unresolved

A mechanism for selecting weights and a test independently of the observed value is missing.
