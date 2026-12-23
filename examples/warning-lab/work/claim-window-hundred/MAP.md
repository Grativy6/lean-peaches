# One takes six · Source map

## About this study

23 December 2026 · Christopher D. Pang with Hearthline. [Summary](README.md) · [Argument](ARGUMENT.md) · [Open the experiment](index.html). The 100 is the cutoff for a least common multiple. The allowance is still sixteen.

## Proof routes

All local results use `Window.Hundred`. Many of the 590 named results check individual prime tables or cover one chunk of a Pascal recurrence.

| Question | Lean route |
| --- | --- |
| Can another warning cost a bit? | [AtHundred](AtHundred.lean) · `count_labels`, `exact_labels`, `label_for_width`, `later_width`, `digits`, `packed_bytes`, `through`. The last theorem is an equivalence on a bounded domain. |
| Why do these 17 steps cover every exponent? | [Bridge](Bridge.lean) · `extend` works with any allowance and prior list of residues. `carry` specializes it to sixteen. [First step](Hop01.lean) · [Last step](Hop17.lean) · [Composition with all earlier lifts](AtHundred.lean) |
| Can we check 17 Pascal columns together? | [Packed](Packed.lean) · `whole`, `one_step`, `top`. [ScanBlock](ScanBlock.lean) · `read_block`, `hit_test`. Each block covers at most 4,096 rows. |
| Which tests can we omit? | [CarryMore](CarryMore.lean) · `keep`, `sufficient`, `next_screen`. [FiveMore](FiveMore.lean) · `survivors`, `new_five`. [SingleFailures](SingleFailures.lean) · `roster`, `single_witnesses`. [LeastTables](LeastTables.lean) · `core_screen`, `sufficient_iff`, `minimum_panels`, `five_left`, `still_exact`. |
| Which primes does a cofactor retain? | [LostPrime](LostPrime.lean) · `lost_at_most_one`, `left_over`, `family_bound`. [CofactorCost](CofactorCost.lean) · `priced_iff`, `seen_baseline`, `must_keep`, `complete_band`, `no_prime`. |
| What does it take to read the label? | [ElevenQuestions](ElevenQuestions.lean) · `only_test`, `compulsory`, `fixed_price`, `gcd_price`. [SixQuestions](SixQuestions.lean) · `same_path`, `forced_route`, `adaptive_price`, `read_one`. [FarAway](FarAway.lean) · `transport`, `prices_at_infinity`. |

## Replay

Use Python 3.11 or later, Bash and the pinned [Lean](lean-toolchain) and [Mathlib](lakefile.toml). Export checks require compatible `leanexport`, `leanchecker` and `lean4lean` on PATH. The [driver](check.py) resolves the pinned inputs from the other study folders. It checks the same 95 [source identities](final-pins.json) before compiling. Each replay creates a fresh temporary build.

```sh
python3 -B build.py
python3 -B survey.py
python3 -B drop.py
lake env python3 -B check.py --controls
python3 -B render.py
node browser.cjs
```

With the Lean environment already configured, omit `lake env`. Use `--compile-only` to skip both export readers. In the recorded run the [46 examples and 17 expected rejections](controls.sh) ran separately on compiled working modules. The [first inventory](HundredAudit.lean) and [supplement](FinalAudit.lean) request axiom reports. The [full record](final-replay.json) covers all 590 results. Only `propext`, `Classical.choice` and `Quot.sound` are admitted by the audit. Both readers use one exported proof object. They share the definitions and claims.

[Direct binomial builder](build.py) · [Prime images](tables.json) · [Pascal cross-check and witness search](survey.py) · [Regenerate the omission certificates](drop.py). These programs refuse to replace different generated files. The Lean replay verifies the supplied source bytes separately.

[Page template](reader.in) · [Display values](cells.json) · [Assembly](render.py) · [Browser checks](browser.cjs). Only the browser test needs Playwright and Chrome. The page runs offline.

## Unresolved

A later actual power remains possible beyond the proven bound. These minima refer to the specified observations. The 170-table minimum concerns the listed 171 tables after the old exponent restriction.
