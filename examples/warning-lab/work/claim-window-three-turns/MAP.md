# Three paths to no · Proof routes

## About this study

23 December 2026 · Christopher D. Pang with Hearthline. [Start here](README.md) · [Argument](ARGUMENT.md) · [Interactive study](index.html). This study uses sixteen swaps and the LCM through 71.

## What to inspect

The Lean names below live in `Window.Three`. A table check is one of the 117 named results. The central equivalence is `explicit_cutoff`.

| Question | Route |
| --- | --- |
| Which phases can reappear? | [Turning](Turning.lean) · `turns_iff`, `least_turns`, `all_readings`, `exact_readings`. These quantify over every continuation of a label. |
| Does each test get its own index? | [Turning](Turning.lean) · `shared_least`, `one_index`, `finite_test`. One common index must serve the whole bank. |
| Where did the earlier restriction come from? | [EarlierCap](EarlierCap.lean) · `start` through `up10` reprice the exact earlier list through 70 with cutoff 9,857. |
| Which prime readings were checked? | [TurnTables](TurnTables.lean) · `verified`, `relevant`, `cycles`, `first_filter`. Eleven tables are inherited and ten are new. |
| Why three? | [ThreeReadings](ThreeReadings.lean) · `lift_phase`, `table_value`, `precisely_three` and `no_continuation`. [ReadingBits](ReadingBits.lean) · `minimal_cycle` shows that three is the least positive return step for the 11,503 reading along this period. |
| Why exactly 11,503? | [Price71](Price71.lean) · `one_left`, `unlimited`, `exactly_nineteen`, `after_cut`, `explicit_cutoff`, `width_label`, `all_twelve`. |
| Which previous passes change the answer? | [Branches](Branches.lean) · `path_zero`, `path_one`, `path_two`, `timeline` and `same_branch`. [SameIndex](SameIndex.lean) · `history_price`, `only_one_before`. |
| Can both tests go green for different exponents? | [SameIndex](SameIndex.lean) · `pairs`, `each_works`, `one_row`, `no_shared_exponent`, `switch_exposed`. |
| How many bits for the reading? | [ReadingBits](ReadingBits.lean) · `message_size`, `exact_bits`, `no_record`, `no_message_needed`. |

## Replay

Use Python 3.11 or later, Bash and the pinned [Lean](lean-toolchain) and [Mathlib](lakefile.toml). Export checks also need compatible `leanexport`, `leanchecker` and `lean4lean` on PATH. The [driver](check.py) resolves the pinned inputs from the other study folders. The package includes sources, not the compiler and Mathlib cache.

```sh
python3 -B tables.py
python3 -B survey.py
lake env python3 -B check.py --controls
python3 -B render.py
node browser.cjs
```

Omit `lake env` in an already configured Lean environment. Use `--compile-only` to omit export checks. The normal replay checks [105 source identities](pins.json), compiles everything in a fresh temporary folder, and audits every [named result](TurnAudit.lean). The local replay reused the 96 previously compiled dependencies after checking their sources. All nine local modules were rebuilt. [Recorded results](replayed.json). Both readers consume one proof export. The axiom audit permits only `propext`, `Classical.choice` and `Quot.sound`. The [38 positive and 17 negative controls](controls.sh) also ran against the local pilot.

[Builder](tables.py) · [Prime images and row witnesses](tables.json) · [Independent numerical survey](survey.py) · [Common pairs](witnesses.json). The builder uses direct binomial sums. The survey recomputes the images by Pascal recurrence and constructs exact rows by Chinese remaindering. Generated files are checked byte for byte.

[Offline template](reader.in) · [Display data](cells.json) · [Assembly](render.py) · [Browser checks](browser.cjs). Only the optional browser checks need Playwright and Chrome. The page has no network dependency.

## Unresolved

The finite screen determines the surviving labels. A later genuine hit at sixteen swaps remains open. The two-prime comparison on copy 17 is a separate experiment from the full prefix on copy 18.
