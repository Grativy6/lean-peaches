# One more bit · Source and verification map

## About this study

22 December 2026 · Hearthline for Chris Pang. [Start](README.md) · [Reader](index.html) · [Argument](ARGUMENT.md).

| Question | Source |
| --- | --- |
| How many futures does a branch contribute? | [Census](Census.lean) counts one period and gives the stable-branch contribution. |
| Can a finite check cover unbounded precision? | [Permanent](Permanent.lean) checks individual branches and [Plateau](Plateau.lean) combines them, including all later digits and the descent to earlier thresholds. |
| Is the starting threshold minimal? | [AtLength](AtLength.lean) handles individual readings. [Price](Price.lean) proves minimality, uniqueness and general private width bounds. |
| What happens to the old positions? | [ForkFlow](ForkFlow.lean) gives the exact number that split and the number contributing twice to each side. |
| Which concrete results passed? | [ExamplesStable](ExamplesStable.lean) covers all 18 allowances, [Twelfth](Twelfth.lean) gives the fourteen-swap split and four restart prices. |
| What can be replayed? | [Proof inventory](CensusAudit.lean), [source hashes](pins.json), [proof record](replayed.json), [runner](check.py), [finite checks](arithmetic.py), [browser controls](browser.cjs). |

## Replay

Use Python 3.11 or newer, [Lean](lean-toolchain) and [the pinned Mathlib](lakefile.toml). Put Mathlib and its dependencies on LEAN_PATH, for example with `lake env` in a prepared checkout. The runner checks all 55 source digests and builds in a temporary directory. Earlier inputs are shared across the study folders. No package download is part of the script.

```sh
python3 -B check.py --compile-only
python3 -B check.py
python3 -B arithmetic.py
node browser.cjs index.html
```

The second command also needs leanexport, leanchecker and lean4lean. The two readers check the same export. All 58 named targets have an axiom inventory. The third command uses independent arithmetic on finite cases. The fourth requires Node, Playwright and Chrome. The reader needs just a browser.

## Unresolved

A single-precision observation and an all-future guarantee have separate tests. The soundness theorem never interprets an unresolved branch as proof of instability.
