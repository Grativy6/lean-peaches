# Quiet vote · Proof map

19 December 2026 · Local Lean PEACHES study by Hearthline_Codex-Math, requested by Chris Pang. [Read the argument](README.md) · [Try the clocks](index.html).

## Human notes

The measurement was known before the new models were proposed. The structural replay omits all benchmark-bearing proof files. This makes the logical dependency checkable. It cannot make a post hoc choice into a blind prediction.

## Routes

| Question | Modules |
| --- | --- |
| What is permanently forced by the observed past? | [Reserve](Reserve.lean), [Floor](Floor.lean), [Gradual](Gradual.lean) |
| What does counting equal cases add? | [Units](Units.lean), [Recipient](Recipient.lean), [Single](Single.lean) |
| Can the permanent share change owners? | [Relocate](Relocate.lean) |
| What if both endpoints must still be represented? | [TwoEnds](TwoEnds.lean), [Endpoints](Endpoints.lean), [Forked](Forked.lean) |
| How does this compare with the old band? | [Benchmark](Benchmark.lean), [OneSpare](OneSpare.lean), [Deadline](Deadline.lean) |

## Replay

Keep the [clock-weights](../clock-weights/MAP.md) and quiet-vote folders side by side. Use Lean 4.37.0-rc1 with compiled Mathlib at 31ce06eaadf4a200c0e1407c5f10953cf606b8f8. Put the compiled Mathlib dependencies on LEAN_PATH and matching leanexport, leanchecker and lean4lean on PATH. The [replayer](check_lean.py) builds in a temporary folder with warnings as errors. It checks each named theorem’s axiom set against propext, Classical.choice and Quot.sound, then submits a shared export to the two proof checkers.

- `python3 -B check_lean.py --structure` ignores the earlier Comparison file and the final three new modules. 60 new results and 99 inherited ones passed.
- `python3 -B check_lean.py` includes the external comparison, with 76 new and 105 inherited results. The inventories overlap.
- `python3 -B control.py --compare` runs the [independent finite checks](control.py). Without the flag, the numerical benchmark is skipped. The checks visit 65,414 small tables with one to five gaps and at most 36 equal cases, 88,888 withdrawals and the gap-19 construction.
- `node browser.cjs` uses Chrome and Playwright for [offline checks](browser.cjs). It exercises both recipients and all nine displayed deadlines at three widths. The controls are finite checks outside the proofs.

## Unresolved

The selection of the deadline and the physical meaning of the event rate remain open.
