# The old eighteen · Source map and replay

## About this study

23 December 2026 · Christopher D. Pang with Hearthline. [Summary](README.md) · [Argument](ARGUMENT.md) · [Interactive study](index.html). This chapter concerns exactly sixteen allowed changes. Every exponent is covered.

The 523 local named statements include many small table checks. The main results are concentrated in the files below. Names use `Window.Exponents`.

| Question | Checked statement |
| --- | --- |
| Which exponents can occur? | [OnlyEighteen](OnlyEighteen.lean) · `all_rows`, `ordinary`, `exact_residues`, `prices` |
| How far away is a later row? | [LargeAddress](LargeAddress.lean) · `capacity`, `greater`, `trillions`, `only_33`, `bytes` |
| Is the two-stage calculation valid? | [RowMask](RowMask.lean) · `make`, `project`. [Repeats](Repeats.lean) · `spread_ok`, `light`, `tight`. [Anchor16](Anchor16.lean) · `anchor`. [Lifting](Lifting.lean) · `lift`. [OldEighteen](OldEighteen.lean) · `stage1` through `stage8`, `full` |
| What happens to 17 through 31? | [ForcedDivisors](ForcedDivisors.lean) · `forces`, `hit_dichotomy`, `gap`, `far_cofactor`, `missing_band`. [TenFactors](TenFactors.lean) · `ten`, `tight_for_screen`, `if_divides` |
| Can the tests accept arbitrarily late wrong rows? | [Inherit](Inherit.lean) · `bad_row`, `late_screen`. [Copies](Copies.lean) and [JointReader](JointReader.lean) · `join_late`, `restore`, `fake`, `collide` |
| How small can a reader be? | [Smallest](Smallest.lean) · `first_exp`, `first_pair`, `recover`. [WhatCounts](WhatCounts.lean) · `criterion`, `full_test`, `blind`. [ReaderResult](ReaderResult.lean) · `direct`, `all_costs`, `full_contract`, `shared_errors`, `one_label` |

## Tables

The first 33 prime tables occupy Meters00 through Meters04. The eight lifts end in Meters05, 06, 08, 10, 12, 14, 17 and 20. [First file](Meters00.lean) · [First family](Meters04.lean) · [Last family](Meters20.lean). [Construction plan and data](tables.json) · [Reproducible builder](build.py). The table proofs use kernel reduction on chunks of at most 1,024 entries. They need to preserve every genuine possibility. The [independent survey](survey.py) also checks equality with the full image.

## Replay

Use Python 3.11 or newer, Bash and the pinned [Lean](lean-toolchain) and [Mathlib](lakefile.toml). Both export checks also require matching leanexport, leanchecker and lean4lean commands on PATH. The [driver](check.py) resolves the pinned inputs from the other study folders.

```sh
python3 -B build.py
lake env python3 -B check.py --compile-only
lake env python3 -B check.py --controls
python3 -B survey.py
python3 -B render.py
node browser.cjs
```

Omit `lake env` inside an already configured environment. The first replay checks the 65 pinned inputs, builds the modules with warnings treated as errors and inspects the target reports. The second adds [42 positive examples and 13 expected failures](controls.sh) and uses both readers on one export. In the recorded run the controls were run separately against the compiled working modules. [Source identities](final-pins.json) · [First inventory](ExponentsAudit.lean) · [Additional inventory](FinalAudit.lean) · [Full record](final-replay.json). Only propext, Classical.choice and Quot.sound were allowed.

[Template](reader.in) · [Display values](cells.json) · [Assembly](render.py) · [Browser checks](browser.cjs). Only the optional browser checks require Playwright and Chrome. The standalone HTML uses no network.

## Unresolved

Every later hit must have one of these exponent remainders. The reported ability to decode a label does not prove equality. We have no upper stopping rule for all remaining rows.
