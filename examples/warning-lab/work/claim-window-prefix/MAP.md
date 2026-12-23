# The seventeenth test · Proof routes

## About this study

23 December 2026 · Christopher D. Pang with Hearthline. [Experiment](index.html) · [What it means](README.md) · [Proof in words](ARGUMENT.md). Named statements in this study use `Window.Prefix`.

## Start with one number

[Seventeenth](Seventeenth.lean) computes a labeled binomial sum at one row. `same_primes`, `count_length` and `fooled` check its prime readings and both ends. `fixed_row` covers every split on this particular row. `all_splits` allows the row to change. `impossible`, `price4200` and `actual_4200` show that the next prime defeats every row at the given exponent.

## Three levels of evidence

| What can we check? | Lean route |
| --- | --- |
| Do candidate rows chosen separately combine? | [RowAssembly](RowAssembly.lean) · `assemble` combines residues and an independent coprime reading. `keep_binary`, `common_row` and `shared_iff` cover arbitrary k ≥ 2. |
| Can we use one exponent? | [PrimeStep](PrimeStep.lean) · `offset`, `join`, `slot_necessary`, `slots_iff`. The period condition is explicit. |
| Does an upper cutoff suffice without a promise? | [Bounded](Bounded.lean) · `measured`, `panels`, `candidates`. [StartingPoint](StartingPoint.lean) reuses the actual earlier table lists with an explicit upper cap of 12,497. |
| Why are smaller cutoffs insufficient? | [RecordRows](RecordRows.lean) · `cover_prime`, `good_rows`, `recovered`. [NearMisses](NearMisses.lean) lists the row and cycle for each relevant prime in each lower example. |
| What happens at each step? | Prime families [97](Watch97.lean), [101](Watch101.lean), [103](Watch103.lean), [107](Watch107.lean). [FourCutoffs](FourCutoffs.lean) · `plateau`, `conditional101` and the individual residue obstructions. |
| Are the lists exact? | [AllNineteen](AllNineteen.lean) · `later_copy`, `eighteen`, `list97`, `list101`, `list103`, `list107`. `across` explains the exceptional continuation at 101. |
| Can a wrong row have the right length too? | [Ends](Ends.lean) · `combined`, `same_budget`, `quiet_iff` and `on_path`. [RateLaw](RateLaw.lean) · `rate_law`, `critical`, `sharp107`, `nineteen_with_length` and `eighteen_with_length`. |
| How sparse are the remaining candidates? | [Spacing](Spacing.lean) · `counts_hit`, `counts_echo`, `spaced` and `track`. [FewPerBand](FewPerBand.lean) · `few` and `logarithmic`. [RateLaw](RateLaw.lean) · `one_fifteenth` and `true_count`. |
| What follows about actual warning bits? | [RunBound](RunBound.lean) · `exact`, `hit_record`, `through107`, `only33`, `next_lap` and `same_band`. |

## Replay

Use Python 3.11 or later, Bash and the pinned [Lean](lean-toolchain) and [Mathlib](lakefile.toml). The two export readers require matching `leanexport`, `leanchecker` and `lean4lean` on PATH. The [driver](check.py) resolves the pinned inputs from the other study folders.

```sh
python3 -B families.py
python3 -B survey.py
lake env python3 -B check.py --controls
python3 -B render.py
node browser.cjs
```

Omit `lake env` in an already configured environment. With `--compile-only` the driver omits the export checks. A normal replay checks all 123 [source identities](final-pins.json) and rebuilds everything in a new temporary directory. The local final export reused the 103 earlier modules compiled from those same sources in this study. All 20 local modules were rebuilt. The [main inventory](PrefixAudit.lean) and [worked example](ShowAudit.lean) together cover 382 named results, including many small table checks. [Recorded replay](final-replay.json). Only `propext`, `Classical.choice` and `Quot.sound` are permitted in those axiom reports. The [47 positive examples and 17 expected failures](controls.sh) were run separately in the original run.

[Prime table builder](families.py) · [Tables](families.json) · [Independent arithmetic](survey.py) · [Concrete common rows and exponents in hexadecimal](witnesses.json). The first program uses direct binomial sums. The second verifies images by Pascal recurrence, and recovers the actual witnesses by Chinese remaindering. The scripts refuse to overwrite different generated files.

[Reader data](cells.json) · [Template](reader.in) · [Assembly](render.py) · [Browser checks](browser.cjs). Only the optional browser checks use Playwright and Chrome. The standalone reader recomputes every selected 4,201-bit count locally.

## Unresolved

No universal classification follows from the cutoffs. The reader and numerical witnesses are separate from the Lean term checks. The two proof readers inspect the same formal statements and proof objects.
