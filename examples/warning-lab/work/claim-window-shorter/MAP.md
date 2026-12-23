# One per root · Source and replay map

## About this study

22 December 2026 · Main-room Hearthline for Chris Pang. [Experiment](index.html) · [Guide](README.md) · [Argument](ARGUMENT.md). The work uses the existing CLEAN PEACHES counting contract and Room A’s separability theorem.

## Start with the mathematical statements

| Question | Source |
| --- | --- |
| Which rows are counted? | [Through64](Through64.lean), especially `included`, `prefix_all` and `all_rows`, gives the ordinary binomial sum, cutoff and unconditional ceiling. |
| What applies to every k ≥ 16? | [NearMiss](NearMiss.lean) defines `rare`, shows every sufficiently late hit qualifies and connects it to the binary roots. [OnePerRoot](OnePerRoot.lean) includes `one_per_root`, `rare_size` and `hits`. |
| Why does the cutoff shrink? | [Comparison](Comparison.lean) gives both limits, a family-wide comparison, the factor 48 and the application to Room A’s stripe table. |
| Where does Room A enter? | [SharedFactor](SharedFactor.lean) uses `Stripes.Phase.rational_separable`. [SmallConstant](SmallConstant.lean) makes the common factor test quantitative and supplies the slope bound. |
| How does a single scale cover every later row? | [ProductLimit](ProductLimit.lean), [LowWitness](LowWitness.lean), [OneScale](OneScale.lean) and [SameSlot](SameSlot.lean) limit vanishing terms, select the scale and check both size comparisons. |
| How does the finite check meet the tail? | [FirstPages](FirstPages.lean) supplies the finite certificate and the implication for each entry. [SmallEcho](SmallEcho.lean) proves why a remainder test can pass automatically and checks row 524,305. |

## Per-allowance certificates

[16](Test16.lean) · [18](Test18.lean) · [20](Test20.lean) · [22](Test22.lean) · [24](Test24.lean) · [26](Test26.lean) · [28](Test28.lean) · [30](Test30.lean) · [32](Test32.lean) · [34](Test34.lean) · [36](Test36.lean) · [38](Test38.lean) · [40](Test40.lean) · [42](Test42.lean) · [44](Test44.lean) · [46](Test46.lean) · [48](Test48.lean) · [50](Test50.lean) · [52](Test52.lean) · [54](Test54.lean) · [56](Test56.lean) · [58](Test58.lean) · [60](Test60.lean) · [62](Test62.lean) · [64](Test64.lean)

Each file checks its seed list, then the earlier candidate positions in groups of at most four branches. The final theorem assembles the page. Serial elaboration keeps the peak memory low. The odd range comes from the previous `Window.Samples.through_sixty_three`.

## Replay

[Input digests](pins.json) · [Lean version](lean-toolchain) · [Mathlib revision](lakefile.toml) · [Runner](check.py) · [Complete inventory](ShorterAudit.lean) · [Replay record](replayed.json).

Use a matching Lake environment with cached dependencies and Python 3.11 or later. The two readers require leanexport, leanchecker and lean4lean on the path. The check runs in a new temporary directory. Allow several GiB of memory and time for compiling and replaying the finite certificates. Earlier inputs are shared across the study folders. Those files are located through the sibling studies. There are 37 new Lean proof modules and the audit driver. [Emit](Emit.lean) is a separate optional calculation outside the proof imports.

```sh
lake env python3 -B check.py --compile-only
lake env python3 -B check.py
python3 -B survey.py
python3 -B render.py
node browser.cjs
```

[Controls](controls.sh) use a fresh TESTDIR and the compiled modules on LEAN_PATH. [Ordinary calculation](survey.py) uses only Python's standard library. It rebuilds the seed list and computes the final binary addresses via differentiation and integer Newton steps. It then projects to each earlier width, recomputes the three tests and checks the [saved counts](cells.json). With the compiled modules available, compare every digit by redirecting `lean -j1 --run Emit.lean` to a new empty scratch file and using `python3 -B survey.py --against` followed by that file’s path.

[Page source](reader.in) · [Assembler](render.py) · [Browser tests](browser.cjs). The reader uses no network. The controls require Node, Playwright and Chrome. The two proof readers check a common export. The browser implementation and independent arithmetic have their own finite tests.

## Separate finite-observation theorem

[Explanation](METERS.md) · [Common progression](FalseAlarms.lean) · [Bound on one step](SmallSteps.lean) · [Any finite family](LeadingDigits.lean) · [Two realized rows and the exact example](TwoRowsSameView.lean).

The second replay starts with 14 of the pinned earlier files, adds four proof modules and [its inventory](MeterAudit.lean) and checks 15 targets using [its own pins](meter-pins.json) and [runner](check_meters.py). [Recorded result](meter-replay.json) · [Example generator](example.py) · [Meter controls](meter_controls.sh) with a fresh TESTDIR and compiled meter modules.

```sh
lake env python3 -B check_meters.py
python3 -B example.py
```

## Unresolved

The exact maximum possible number of later hits is open. The count of root addresses is a ceiling on qualifying rows. The upper bound is compatible with none of the addresses ever being occupied by a true hit.
