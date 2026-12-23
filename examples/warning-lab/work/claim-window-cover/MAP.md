# Binary endings · Source and verification map

## About this study

22 December 2026 · Hearthline for Chris Pang. [Introduction](README.md) · [Reader](index.html) · [Argument](ARGUMENT.md)

| Question | Lean source |
| --- | --- |
| Why is the list small? | [Interpolation](Interpolation.lean) bounds all Lagrange weights on one ball. [Endings](Endings.lean) defines the exact cover, forced answers, least depth and minimum number of entries. [CoverBound](CoverBound.lean) relates binary digits to the norm. |
| Does this apply to the actual counter? | [Slice](Slice.lean) builds the polynomial with the same values as Window.K.ways at every natural input and proves atlas_bound. |
| How many full endings? | [FullDepth](FullDepth.lean) characterizes the last digit by the response of a smaller counter. [DeepCount](DeepCount.lean) and [ZeroPlaces](ZeroPlaces.lean) prove the bijection and binary zero count. |
| How much must a receiver keep? | [Prices](Prices.lean) covers any one given reading and the original WithPublic contract for all readings. |
| How can I check a specific list? | [Certificate](Certificate.lean) lifts a finite period test plus rejected examples to the exact list. [SevenAgain](SevenAgain.lean) covers six endings, 167 futures, eight private bits, the odd contrast and sharpness at sixteen. |
| What was checked? | [Named inventory](CoverAudit.lean), [source pins](pins.json), [record](replayed.json), [replay](check.py), [arithmetic](arithmetic.py) and [browser tests](browser.cjs). |

## Replay

Use Python 3.11 or later and [Lean 4.37.0-rc1](lean-toolchain). Supply the [pinned Mathlib revision](lakefile.toml) and dependencies on LEAN_PATH, for example with `lake env` in a prepared project. Earlier inputs are shared across the study folders. The replay checks all 34 source digests and builds from source in a temporary directory. It never downloads a package.

```sh
python3 -B check.py --compile-only
python3 -B check.py
python3 -B arithmetic.py
node browser.cjs index.html
```

The second command adds leanexport, leanchecker and lean4lean. Two readers reviewed the same exported proof terms for 64 named results. They share definitions, statements and export. The third command checks displayed arithmetic by expanding exact binomial counts into groups from the empty ending. The fourth uses Playwright and Chrome. The offline page itself needs only a browser.

## Unresolved

The list bound counts low-digit conditions. A general formula for the number of shorter endings at arbitrary even readings remains open here. The reader and the tests are executable demonstrations outside the Lean proof.
