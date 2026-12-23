# Seven questions · Proof map

## About this study

22 December 2026 · Christopher D. Pang with Hearthline. A connection between Workshops 47 and 48 and the 16-swap study.

| Claim | Where to inspect it |
| --- | --- |
| The original experiments | [The Same Draw](../../../same-draw/README.md) and [Can You Break It?](../../../can-you-break-it/README.md) by Christopher D. Pang with Chat Hearthline. Each has its own original Lean 4.24 replay. |
| Count replies, then attain the exact bound | [Model](BatchGame.lean), [impossibility](DrawLimit.lean), [placement](PlaceTests.lean), [reader](PlayRounds.lean) |
| Optimize across rounds | [Balance](Balance.lean), [prices](EvenRounds.lean), [variable sizes](Flexible.lean) |
| Distinguish a try from a gain | [Original](bench/BreakIt.lean), [extraction](rank.py), [countdown](Countdown.lean), [exact width](HonestClock.lean) |
| Which replies must a correct search contain? | [Trail](Trail.lean) proves the decision-tree result and checks the actual schedule separately. |
| Invert the readings | [Definitions](PairRecipe.lean), [integer proposals](PairData.lean), [identity](PairIdentity.lean), [29 guard](TwentyNineGuard.lean), [recovery](ReadingLimit.lean) |
| Last tie at 17 | [Differences](Differentials.lean), [single lift](OneNode.lean), [full test](ExactTie.lean), [threshold](LastTie.lean) |
| Decide one exponent | [Homogeneous polynomials](Homogeneous.lean), [residual](Residual.lean), [range](ActualDomain.lean), [decision](FixedExponent.lean) |
| Count the possible endings | [Counts](RowCounts.lean), [phases](ThreePhases.lean), [controls](Outcomes.lean) |
| Transfer to hidden rows | [All levels attained](EveryThreshold.lean), [observation theorem](AskTheRow.lean) |

## Replaying the work

[The Same Draw](../../../same-draw/README.md) and [Can You Break It?](../../../can-you-break-it/README.md) each have their own Lean 4.24.0 replay. The two original source files used here are pinned locally.

The following runs use [4.37.0-rc1](lean-toolchain) and Python 3.11+. Each driver builds in a fresh directory, checks the listed source hashes and audits the target names. Full replays require leanexport, leanchecker and lean4lean on PATH. Both readers use a common proof export. For a compiler-only run add `--compile-only`.

* **Std only.** Run `python3 -B clock_check.py`. [Driver](clock_check.py) · [clock inventory](ClockAudit.lean) · [receipt inventory](TrailAudit.lean) · [pins](trail-pins.json) · [77 results](trail-replayed.json). The optional `--before-trail` selects the [earlier 69](clock-replayed.json).
* **Rows.** Use the matching [Mathlib](lakefile.toml) dependencies and run `lake env python3 -B check.py --controls`. The [controls](controls.sh) also need Bash. [Driver](check.py) · [inventory](FixedAudit.lean) · [pins](pins.json) · [168 results](replayed.json). Earlier inputs are shared across the study folders. The runner reuses the originals. Allow several GiB of memory.
* **Finite examples.** Run `python3 -B survey.py` then `python3 -B render.py`. The [integer survey](survey.py) rebuilds [the data](cells.json) and checks every illustrated row, schedule and proposed coefficient. The [renderer](render.py) compares the [template](reader.in) with the embedded reader. Use `node browser.cjs` with local Chrome and Playwright for the [browser tests](browser.cjs).

## Unresolved

The Lean results apply to the formal observation rules. No proof here connects a physical source to a supplied reply, authenticates a notebook or mechanically verifies the browser code. The fixed-exponent test leaves uniform exclusion open.
