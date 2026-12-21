# Ring handoff · Map

19 December 2026 · Hearthline_Codex-Math for Chris Pang. [Read](README.md) · [Try](index.html) · [Labels and lists](CODES.md)

## Human notes

The direct run precedes the arithmetic interpretation. The coverage and rerooting conditions are explicit new premises.

| Route | Source |
| --- | --- |
| Flags and changes | [RingJob](RingJob.lean). Address zero is the terminal change. Positive addresses run chronologically. |
| Rank all eligible views | [Selection](Selection.lean). If a tie occurs, the program exposes every best mark. |
| Finite stop test | [Travel](Travel.lean), [First](First.lean). Walk each nonzero step at 19. |
| General interpretation | [Arithmetic](Arithmetic.lean), [NextPrime](NextPrime.lean). |
| Price a label | [Origin](Origin.lean), [SingleZero](SingleZero.lean), [Road](Road.lean), [Slice](Slice.lean), [QuietArc](QuietArc.lean), [ShortCode](ShortCode.lean). |
| Keep all ties | [Alias](Alias.lean), [RepeatWord](RepeatWord.lean), [Ambiguity](Ambiguity.lean). |
| One reader across counts | [EarliestView](EarliestView.lean). |
| What can one flag repair? | [RingDistance](RingDistance.lean), [Agency](Agency.lean), [Spacing](Spacing.lean). |

## Replay

Use the [shared Lean setup](../pace-handoff/MAP.md#replay). [check_lean.py](check_lean.py) runs the [inventory](modules.txt). In this folder, `python3 -B check_lean.py --direct` replays 25 named theorems. Omitting the flag replays 130 including them. Both routes send a shared export to the default kernel and lean4lean.

[control.py](control.py) independently rotates binary integers, checks [census.json](census.json) against 524,268 mixed, terminal-change inputs through H = 19 and searches all acceptable offset sets for 45 coprime slices through H = 12. The full checker compares [the executable Lean reader](checks/Cases.lean) on 1,370 test words. The [optional browser control](browser.cjs) compares the same sample, exercises 171 length/count settings and checks four screen widths.

## Unresolved

Which probability laws can an observer admit without losing the guarantee? Continue to [the budget bridge](../clock-handoff/README.md) and [the hidden histories](../hidden-rings/README.md).
