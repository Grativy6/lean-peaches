# The price of a block · Lean map

## About this study

23 December 2026 · Christopher D. Pang with Hearthline. [Read the result](README.md) · [Walk through the proof](ARGUMENT.md) · [Play](index.html) · [Inspect the threshold](k17.bin).

| Question | Source in Window.BlockPrice |
| --- | --- |
| Which starts really qualify? | [StartInterval](StartInterval.lean) · `starts`, `trace`. [LabelCost](LabelCost.lean) · `plan_price`, `all_price`. [SeventeenBlocks](SeventeenBlocks.lean) · `exact_cost`, `where_start`, `stated`, `all_are_blocks`, `bits` |
| How far must any second hit lie? | [OneOver42](OneOver42.lean) · `power_all`, `power_long`, `power_main`, `binomial_price` |
| What does this settle in a given window? | [ShortThreshold](ShortThreshold.lean) · `witness`, `fixed_window`, `big_multiplier`, `seventeen`. [SmallRecord](SmallRecord.lean) · `binomial_window`, `classify`, `seventeen_at_boundary` |
| Where do the estimates meet? | [FourBills](FourBills.lean) · `Band.pressure`, `Band.impossible`. [BandSize](BandSize.lean) · scale and constants |
| How often can a slope recur? | [WholeBlocks](WholeBlocks.lean), [RepeatCost](RepeatCost.lean), [LocalSweep](LocalSweep.lean) |
| Why do those estimates apply? | [SieveFrame](SieveFrame.lean), [SweepScale](SweepScale.lean), [TotalReading](TotalReading.lean) · `Band.mid` |
| What is the weight of a prime? | Under `Sieve` see [SquarefreePrice](SquarefreePrice.lean), [TotientPanel](TotientPanel.lean), [DivisorRate](DivisorRate.lean), [ActualCost](ActualCost.lean), [Score](Score.lean) and [Primes](Primes.lean) |
| Which primes contribute twice? | [Twice](Twice.lean) · `count_squares`. [PowerCost](PowerCost.lean) · `absolute_cap` |
| What made the last band cheaper? | [StepSpacing](StepSpacing.lean) · `farther_apart`, `coarser`. [CountAgain](CountAgain.lean), [NewTail](NewTail.lean) |

## Replay

The [driver](check.py) resolves the pinned inputs from the other study folders. [Source digests](final-pins.json) cover all 102 inputs including the two lists of targets, [BlockAudit](BlockAudit.lean) and [LabelAudit](LabelAudit.lean). [Replay record](final-replay.json) · [Driver](check.py).

Use Python 3.11 or later, Bash and the pinned [Lean](lean-toolchain) and [Mathlib](lakefile.toml) environment. Full replay also uses leanexport, leanchecker and lean4lean on PATH. From the kit folder with dependencies available, omit `lake env` if already in the environment.

```sh
lake env python3 -B check.py --compile-only
lake env python3 -B check.py --controls
python3 -B survey.py
python3 -B render.py
node browser.cjs
```

The first command compiles with warnings treated as errors and checks the axiom reports. Only propext, Classical.choice and Quot.sound are allowed. The second repeats that build, runs [35 examples and 12 deliberate failures](controls.sh), and checks a shared export with two readers. In the recorded run the controls ran separately against the same modules. The two readers saw the same mathematical claims and proof data.

[Finite calculations](survey.py) reproduce the [sample](k17.bin) and [display values](cells.json). [Page builder](render.py) checks the [template](reader.in) against [the reader](index.html). The optional [browser test](browser.cjs) uses Playwright and Chrome. The page itself works offline without any of these tools.

## Unresolved

The numerical test suite checks the illustration separately from the proofs. The all-allowance classification, a stopping rule for the remaining even cases, and the best attainable exponent remain open.
