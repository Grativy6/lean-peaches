# Beyond every fixed multiple of k² · Replay map

## About this study

23 December 2026 · Christopher D. Pang with Hearthline. [Guide](README.md) · [Mathematical argument](ARGUMENT.md) · [Offline reader](index.html).

## Where to start in Lean

The main namespace is `Window.Beyond`. The rational sieve uses `Window.Beyond.Filtering`. The 40 earlier source files in the portable kit’s prior folder include the width rule, the linear and quadratic exclusions and the prime tests.

| Question | Source |
| --- | --- |
| What about any fixed multiple? | [BeyondSquare](BeyondSquare.lean) · `beyond`, `finite_exceptions`, `one_objection` |
| What is the improved, explicit threshold? | [FixedTarget](FixedTarget.lean) · `given_multiple`, `given_power`, `finite_test`, `seventeen_square` |
| How large must n be compared to k? | [MovingScale](MovingScale.lean) · `moving`, `scale_at` in [FixedTarget](FixedTarget.lean) and [Rate](Rate.lean) · `every_row`, `growing_rate` |
| Which supplies can pay for the outer coefficient? | [MiddleBand](MiddleBand.lean), [FactorSplit](FactorSplit.lean), [Scales](Scales.lean), [LatePrice](LatePrice.lean) |
| Which factor pairs can crowd together? | [DivisorMotion](DivisorMotion.lean) · `unique_motion`, [Packing](Packing.lean), [ShortDivisors](ShortDivisors.lean), [ThinInterval](ThinInterval.lean) |
| Why do the prices conflict? | [Escape](Escape.lean) · `Budget.escape` and `Budget.cross` |
| Can fixed residue classes suffice? | [SparsePanel](SparsePanel.lean) · `wheel_ok`, [MiddleBand](MiddleBand.lean) · `wheel_price` |
| Why is the interval bound cheaper with weights? | [SquareMass](SquareMass.lean), [DyadicMass](DyadicMass.lean), [DivisorWeights](DivisorWeights.lean), [MainTerm](MainTerm.lean), [WeightCost](WeightCost.lean), [IntervalCost](IntervalCost.lean), [SquareAverage](SquareAverage.lean) · `local_sieve` |
| Where do 1,928 and 242 come from? | [LogPanel](LogPanel.lean) · `short_price`, `reserve_limit`, `time_ready` |

The factorial threshold in BeyondSquare is sufficient for the qualitative result. The improved threshold in FixedTarget is the one used by the reader.

## Replay

[Lean pin](lean-toolchain) · [Mathlib pin](lakefile.toml) · [Source hashes](final-pins.json) · [Final transcript and axioms](final-replay.json) · [Driver](check.py).

With Python 3.11+, Bash, the pinned Lean and Mathlib, leanexport, leanchecker and lean4lean available, run the following from this study folder. Omit `lake env` in an already configured Lean environment.

```sh
lake env python3 -B check.py --compile-only
lake env python3 -B check.py --controls
python3 -B survey.py
python3 -B render.py
node browser.cjs
```

The full replay builds 64 inputs with warnings treated as errors. The two target lists [BeyondAudit](BeyondAudit.lean) and [ScaleAudit](ScaleAudit.lean) cover 105 named theorems. The only allowed axioms are propext, Classical.choice and Quot.sound. The two readers check the same export. Compile-only skips the export. [Controls](controls.sh) check 38 positive cases and reject 12 false statements.

The [finite arithmetic checks](survey.py) reproduce the [display data](cells.json). The [builder](render.py) reproduces the bundled [page](index.html) from the [template](reader.in). The optional [browser tests](browser.cjs) require Playwright and Chrome. The reader itself works offline.

## Unresolved

The optimal threshold for a given multiplier is unknown. An explicit finite rectangle does not make exhaustive enumeration feasible. The general classification across unbounded row ratios remains open.
