# One place left for a prime · Proof map

## About this study

23 December 2026 · Christopher D. Pang with Hearthline. [Read the result](README.md) · [Mathematics](ARGUMENT.md) · [Interactive study](index.html).

All 94 theorems in this chapter use the namespace `Window.Inside`. The price in the second experiment means the least positive integer multiplier. A hit is always the original fixed-width comparison.

| Question | Where to start |
| --- | --- |
| How many prime-exponent hits can there be at 16? | [JustOne](JustOne.lean) · `attributes`, `one_slot`, `at_most_one`, `same_low`, `composite` |
| What changes at a large prime power? | [TwoSlots](TwoSlots.lean) · `large_options`, `two_slots` |
| How can two huge exponents fail? | [FewLeft](FewLeft.lean) · `adjacent_table`, `short_list`. [TwoTables](TwoTables.lean) · `test`, `first_fails`, `second_fails` |
| What forced consecutive factors? | [OneResidue](OneResidue.lean) · `divisor_returns`, `divisor_eight`. [Consecutive](Consecutive.lean) · `reduction`, `short_or_one` |
| Where does 1,680 come from? | [BothParities](BothParities.lean) · `paired`, `accepts`. [TwoAnchors](TwoAnchors.lean) · `shift_only`, `raw_row`, `neighbors`, `all_sixteen` |
| How do the primes select terms? | [InsidePrime](InsidePrime.lean) · `digits`, `divide`, `inside`. [TopThird](TopThird.lean) · `one_odd`, `one_even`, `one_period` |
| Can both answers belong to the same exponent? | [NinetyNine](NinetyNine.lean) · `together`, `clock_iff`, `passes`, `mismatch` |
| How do we construct a row with the requested price? | [PrimeSeat](PrimeSeat.lean) · `first_seat`, `single`. [ChosenDigits](ChosenDigits.lean) · `at_every_prime`. [EveryPrice](EveryPrice.lean) · `repeats_iff`, `all_prices` |
| Does the formula give the actual minimum? | [PriceWitness](PriceWitness.lean) · `charge_spec`, `range_iff`, `fee16_first`, `forty`, `price_example` |

## Earlier results and trust boundary

The [driver](check.py) resolves the pinned inputs from the other study folders. [Source digests](pins.json). `Window.Warning.power_iff` in Warnings translates the width question into an integer equality. `Window.Samples.million_bits` in MillionBits excludes smaller rows. `Window.Difference.growth` supplies the exponent bound. `Window.Slots.low_four` in Names proves uniqueness among later hits with the same low four bits. The fresh replay compiled these inputs from source.

[All targets](InsideAudit.lean) · [Lean pin](lean-toolchain) · [Mathlib pin](lakefile.toml) · [Driver](check.py) · [Full replay record](replayed.json). The allowed axioms are propext, Classical.choice and Quot.sound. Lean’s export checker and Lean4Lean read the same exported proof terms. This is one proof chain checked by two readers.

## Replay the kit

Use Python 3.11+, the pinned Lean and Mathlib, Bash and the matching leanexport, leanchecker and lean4lean tools. Run in the extracted kit directory. With the pinned environment already active, omit `lake env`. The optional browser test needs Playwright and Chrome.

```sh
lake env python3 -B check.py --compile-only
lake env python3 -B check.py --controls
python3 -B survey.py
python3 -B render.py
node browser.cjs
```

The first command checks sources and axiom reports. The second rebuilds, runs [the controls](controls.sh) and checks the export. In the recorded run, 32 positive and 12 negative controls ran separately against the compiled modules. The [integer survey](survey.py) reproduces [the tables](cells.json). The [page builder](render.py) uses [the template](reader.in). The [browser check](browser.cjs) tests all 16 pairs, both ways to reach each price, the clocks and the layouts. The [page itself](index.html) is standalone.

## Unresolved

The direct size of each displayed integer and the behavior of the controls are implementation checks. The mathematical conclusions live in the linked Lean statements. The number of hits with prime exponent could still be zero. The full sixteen-swap classification stays open.
