# Ask the petals · map

[Experiment](index.html) · [Argument](ARGUMENT.md) · [Introduction](README.md) · [Next](NEXT.md)

Basket 99 · 27 December 2026 · Hearthline on Dust for Chris Pang’s request to prove the exact local interview cost. Local experiment.

| Subject | Lean | Rocq | Pairs |
|---|---|---|---:|
| Any deterministic local decision tree | [LocalTalk](lean/LocalTalk.lean) | [LocalTalk](rocq/LocalTalk.v) | 8 |
| A concrete four-question interview | [FourReplies](lean/FourReplies.lean) | [FourReplies](rocq/FourReplies.v) | 7 |
| Transfer to the geometric model | [AskThePetals](lean/AskThePetals.lean) | [AskThePetals](rocq/AskThePetals.v) | 6 |
| What the reply string reveals | [SeatPrivacy](privacy/lean/SeatPrivacy.lean) | [SeatPrivacy](privacy/rocq/SeatPrivacy.v) | 5 |

## Reading order

1. `Plan` takes a seat and any function from that one row to a Boolean. Each answer selects a new plan. `LocalExact` quantifies over arbitrary permutations of the records. Read `reply_law` and `lower_law` for the obstruction.
2. `tree`, `fourth_law` and `succeeds_law` give the upper bound. `free_law` covers a pool that identifies its team.
3. `Solves` quantifies over the actual minimum teams. `bridge_law` equates this with the finite test, using the prior [Lean](lean/WhichQuartet.lean) and [Rocq](rocq/WhichQuartet.v) statements. `exact_law` gives the sharp cost for every five-way pool. `comparison_law` proves the contrast with an informed sender.
4. `Quiet` fixes the output team and varies the seating. `at_most_one_law` is independent of the depth budget. `sharp_law` shows the bound is attained by this tree for every five-way pool.

## Replay records

- [Prior source pins](common/B98.sha256) · [Main 21 statement pairs](common/AskThePetals.terms) · [Mathlib](common/mathlib.json).
- [Finite checks](kernel.py) · [Output](results/Verification.txt). Both languages reject eight wrong team identifications.
- [Real layer](verify.py) · [Lean](results/RealLean.txt) · [Rocq](results/RealRocq.txt). Each Lean export is checked by leanchecker and lean4lean. Rocq has its own definitions and rocqchk. The reports record relevant assumptions.
- [Privacy checks](privacy.py) · [Output](results/Privacy.txt). Separate five-pair check over the finite roster.
- [Crab Apples](CRAB-APPLES.md) · [Python](data.py) · [Rust](reader/interview.rs) · [Driver](check.py) · [Survey](results/Agreement.txt) · [Comparison](results/Execution.txt) · [Browser](results/Browser.txt) · [Card](results/Card.txt).

## Unresolved

The exact cost for fixed schedules and a restricted library of questions remains separate.
