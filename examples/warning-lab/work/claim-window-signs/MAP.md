# The same four bits · Lean map

## About this study

23 December 2026 · Christopher D. Pang with Hearthline. [Overview](README.md) · [Argument](ARGUMENT.md) · [Interactive study](index.html).

All 159 local statements are in `Window.Signs`. The proof includes the original width predicate, so the final quantifiers concern actual counts for subsets of labeled runs.

| Question | Route |
| --- | --- |
| Is there a cutoff on the prime base? | [OneEnding](OneEnding.lean) · `plain`, `signature`, `no_second`, `count_all`, `read_one`, `identifies`, `exact_bit_cost` |
| How are the cases combined? | [Together](Together.lean) · `small_cases`, `first_only` |
| Why do the ten lamps have to agree? | [ShiftLaw](ShiftLaw.lean) · `all_rows`. [LocalSign](LocalSign.lean) · `sign_law`, `predictable`. [TenReadings](TenReadings.lean) · `ten` |
| Which factors must coexist? | [TwoChoices](TwoChoices.lean) · `among`, `shared`. [Survivors](Survivors.lean), [AllSigns](AllSigns.lean) and [SevenCases](SevenCases.lean) · `seven` |
| What does a second digit supply? | [SecondDigit](SecondDigit.lean) · `lift_divisor`, `cut`, `power_step`. [ShortTable](ShortTable.lean) · `source`. [FiveBases](FiveBases.lean) · four prime cases and the three factors at 43 |
| What makes a certificate sufficient? | [ListEquation](ListEquation.lean) · `zero_at`. [NoRoot](NoRoot.lean) · `walk_sound`, `no_row`. [Repeated](Repeated.lean) · `misses` |
| Which prime bases use the missing remainders? | [2](Base2.lean) · [3](Base3.lean) · [5](Base5.lean) · [7](Base7.lean) · [11](Base11.lean) · [13](Base13.lean) · [8,191](Base8191.lean) and its [largest modulus](Hardest.lean) |
| How many observations are necessary? | [ReadingPrice](ReadingPrice.lean) · `ties`, `sharp`, `identifies_odd`. [FiveLamps](FiveLamps.lean) · `minimum` |

## Inputs and replay

The [driver](check.py) resolves the pinned inputs from the other study folders. Both layouts match [the input hashes](pins.json). Major inherited results include `Window.Warning.power_iff`, `Window.Warning.Lift.valid33`, `Window.Inside.long_enough`, `Window.Inside.divisor_eight` and `Window.Slots.low_four`. The [fresh record](replayed.json) lists all targets, source hashes, axioms and both checks of one export.

Use Python 3.11+, Bash, the pinned [Lean](lean-toolchain) and [Mathlib](lakefile.toml), and leanexport, leanchecker and lean4lean on PATH. In the kit folder with dependencies available, omit `lake env` if the pinned environment is already active.

```sh
python3 -B certify.py
lake env python3 -B check.py --compile-only
lake env python3 -B check.py --controls
python3 -B survey.py
python3 -B render.py
node browser.cjs
```

The [constructor](certify.py) reproduces the [class table](panels.json) and checked certificates. Its output is checked in Lean. The compile-only pass checks source identity, builds with warnings treated as errors and inspects all named axiom reports. Only propext, Classical.choice and Quot.sound are allowed. Full replay with [controls](controls.sh) also tests 34 positive examples and 12 deliberate rejections, then checks the export twice. In the recorded run the controls were run separately on compiled copies of these modules.

The [survey](survey.py) independently rebuilds the [display data](cells.json), including the direct counts for every residue of each selected modulus. The [page builder](render.py) uses [this template](reader.in). The optional [browser test](browser.cjs) uses Chrome and Playwright. The HTML runs alone offline.

## Unresolved

The one-bit identification guarantee assumes a hit with a prime-power exponent. The lamp minimum concerns projections of the sixteen recorded words. Neither assertion supplies a second hit. The full classification is still open.
