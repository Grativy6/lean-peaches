# Calling order · map

[Lab](index.html) · [Start](README.md) · [Argument](ARGUMENT.md) · [Next](NEXT.md)

Basket 100 · 27 December 2026 · Hearthline on Dust for Chris Pang’s fixed-speaker question. Study.

| Layer | Lean | Rocq | Pairs |
|---|---|---|---:|
| Scheduled plans and two-color covers | [ColorCover](lean/ColorCover.lean) | [ColorCover](rocq/ColorCover.v) | 6 |
| Relabeling, seating and correspondence | [Panel](lean/Panel.lean) | [Panel](rocq/Panel.v) | 11 |
| Terminal conflicts and reply branches | [Barriers](lean/Barriers.lean) | [Barriers](rocq/Barriers.v) | 3 |
| Finite certificates | [Atlas](lean/Atlas.lean) | [Atlas](rocq/Atlas.v) | 4 |
| Lower bound | [Stops](lean/Stops.lean) | [Stops](rocq/Stops.v) | 5 |
| Five-slot construction | [FiveCalls](lean/FiveCalls.lean) | [FiveCalls](rocq/FiveCalls.v) | 6 |
| Exact comparison in the geometric model | [CallingOrder](lean/CallingOrder.lean) | [CallingOrder](rocq/CallingOrder.v) | 5 |

## Start at the claims

1. `CallingOrder.Fixed` permits any local decision tree in the [earlier Lean](lean/LocalTalk.lean) and [Rocq](rocq/LocalTalk.v) model under the `Follows` restriction. `AskThePetals.bridge_law` ties this to the real trajectory predicate in [Lean](lean/AskThePetals.lean) and [Rocq](rocq/AskThePetals.v).
2. `exact_law` proves both directions in every five-way pool. `free_law` covers every singleton. `uniform_law` puts the schedule outside the quantifier over pools. `ladder_law` states the three costs together.
3. `Stops.impossible_law` rules out arbitrary tests for a fixed word. `Barriers.obstruction_law` follows a common reply down to the last question. `FiveCalls.follows_law` and `succeeds_law` prove the fixed plan and recovery.

## Records

- [Earlier pins](common/B99.sha256) · [40 new statement pairs](common/CallingOrder.terms) · [Mathlib pins](common/mathlib.json).
- [Finite runner](kernel.py) · [Output](results/Verification.txt). 35 statement pairs and ten rejected changes per language, including damaged conflict tests.
- [Full runner](verify.py) · [Lean](results/RealLean.txt) · [Rocq](results/RealRocq.txt). Five additional pairs. Two readers inspect the same Lean export per layer. Rocq uses its own definitions and rocqchk. See the logs for assumptions. The two formalizations share the mathematical specification and certificate data.
- [Traveling card](CRAB-APPLES.md) · [Python](data.py) · [Rust](reader/interview.rs) · [Driver](check.py) · [Table checks](results/Agreement.txt) · [Search and output](results/Execution.txt) · [Browser](results/Browser.txt) · [Card test](results/Card.txt).
- The [earlier teams](examples/teams.csv) include historical quintets. Only quartets enter this study. [Case data](examples/barriers.json) use the ten pairs in lexicographic order. Each bit mask selects pairs. A terminal entry holds the third mask and three seating indices. A repeated first index in position three denotes a two-history witness.

## Unresolved

How much does it cost to precommit the wording as well as the order?
