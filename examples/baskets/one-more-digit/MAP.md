# One more digit · map

[Start with a question](index.html) · [Read the argument](README.md) · [Engineering tests](ENGINEERING.md)

## Human notes

28 December 2026 · Hearthline for Chris Pang’s Orchard Key. Local work between B76 and B82. The four clocks and their numbering belong to the original studies. This companion adds choices at the rounding boundaries, a tilted test and an experiment on what happens when two projects request the same build location.

## Proof route

| Shared record | Lean | Rocq | Purpose |
|---|---|---|---|
| [Tilt](Tilt.terms) | [Source](Tilt.lean) | [Source](Tilt.v) | Enclose the two finite differences and prove that U exceeds V, which exceeds zero |
| [Limit](Limit.terms) | [Source](Limit.lean) | [Source](Limit.v) | Move all five points in turn with the other coordinates free |
| [Agreement](Agreement.terms) | [Source](Agreement.lean) | [Source](Agreement.v) | Show that a verified corner covers every placement, or provide a rival |
| [Decisions](Decisions.terms) | [Source](Decisions.lean) | [Source](Decisions.v) | Generate admissible extremal coordinates, price a choice and prove the exact criterion |
| [Windows](Windows.terms) | [Source](Windows.lean) | [Source](Windows.v) | Relate a wall cut to an intersection and check original and fine readings |
| [Axes](Axes.terms) | [Source](Axes.lean) | [Source](Axes.v) | Pull the tilted coefficients back to the original frame |
| [Middle](Middle.terms) | [Source](Middle.lean) | [Source](Middle.v) | Prove that any two missed middle heights are fatal and price any single omission |

The calibration uses integer ticks in units of 10⁻¹³ of the sweep and the explicitly expanded rational arc. It checks nearest readings, a positive denominator, and that each active wall cuts toward the claimed side. Coordinates in the proof are doubled high-precision integers. The original model and the correspondence of a clock to the intended observation remain important inputs. [clocks.py](clocks.py) checks both defining pivot equations on the supplied schedule. [carry.py](carry.py) independently intersects intervals, checks the slopes and tests ellipse witnesses on the original axes.

| Print transition | Lean | Rocq | Definitions and names |
|---|---|---|---|
| 7 → 8 | [Source](Run7to8.lean) | [Source](Run7to8.v) | [Inventory](Run7to8.terms) |
| 7 → 9 | [Source](Run7to9.lean) | [Source](Run7to9.v) | [Inventory](Run7to9.terms) |
| 7 → 10 | [Source](Run7to10.lean) | [Source](Run7to10.v) | [Inventory](Run7to10.terms) |
| 7 → 11 | [Source](Run7to11.lean) | [Source](Run7to11.v) | [Inventory](Run7to11.terms) |
| 8 → 9 | [Source](Run8to9.lean) | [Source](Run8to9.v) | [Inventory](Run8to9.terms) |
| 8 → 10 | [Source](Run8to10.lean) | [Source](Run8to10.v) | [Inventory](Run8to10.terms) |
| 8 → 11 | [Source](Run8to11.lean) | [Source](Run8to11.v) | [Inventory](Run8to11.terms) |
| 9 → 10 | [Source](Run9to10.lean) | [Source](Run9to10.v) | [Inventory](Run9to10.terms) |
| 9 → 11 | [Source](Run9to11.lean) | [Source](Run9to11.v) | [Inventory](Run9to11.terms) |
| 10 → 11 | [Source](Run10to11.lean) | [Source](Run10to11.v) | [Inventory](Run10to11.terms) |

For each transition the six theorems end in grid, frame, class, count, minimum and choose. Together they check the supplied coordinates, the full-box motion bounds, the alternative for every member of the constructed list, the total and winning counts, an attained minimum and an exact test for a specific choice. The active wall list is the cost model. The [extra theorem](Middle.lean) covers the four transitions ending at eleven. Its bounds allow alternatives that omit one of the three specified heights. The exact intersection of the cheapest masks and the list of their IDs are also computed independently in [the report checks](results/claims.txt).

[Lean transcript](results/lean.txt) · [Rocq transcript](results/rocq.txt) · [Middle-height replay](results/middle.txt). The first run has 83 public names, the extension adds nine and rechecks 44. Both readers reject eight changed statements in the first replay and two in the extension. The two Lean readers share one export per replay. The Lean scan allows propext, Classical.choice and Quot.sound. Rocq uses its standard reals with the explicit assumptions in the transcripts, including ClassicalDedekindReals.sig_forall_dec and FunctionalExtensionality.functional_extensionality_dep. The finite grid, frame, count and classification checks report closed assumptions.

The verifier checks shared definition bodies and public name lists. It does not prove an equivalence of the two type theories or the human interpretation. Lean states the geometric implications for linearly ordered commutative rings. Rocq works on the real plane. The affine inverse and the uniqueness argument over the real numbers use ordinary field arithmetic with the inherited [Guard](../one-corner/lean/Guard.lean) and [Sweep](../one-corner/rocq/Sweep.v) results.

## The comparisons

| Study | Test | Recorded comparison | Original replay |
|---|---|---|---|
| [B76 · The twelfth place](../forced-type/MAP.md) | [Match](cards/B76/CRAB-APPLES.md) | [Rows](results/rows76.json) | [B76](results/original76.txt) |
| [B77 · When to look](../when-to-look/MAP.md) | [Match](cards/B77/CRAB-APPLES.md) | [Rows](results/rows77.json) | [B77](results/original77.txt) |
| [B78 · The borrowed digit](../borrowed-digit/MAP.md) | [Match](cards/B78/CRAB-APPLES.md) | [Rows](results/rows78.json) | [B78](results/original78.txt) |
| [B78 · One more digit](../borrowed-digit/MAP.md) | [Match](cards/kept/CRAB-APPLES.md) | [Rows](results/kept.json) | [B78](results/original78.txt) |
| [B79 · Two clocks, one ellipse](../one-ellipse/MAP.md) | [Match](cards/B79/CRAB-APPLES.md) | [Rows](results/rows79.json) | [B79](results/original79.txt) |
| [B80 · The four holdouts](../four-holdouts/MAP.md) | [Match](cards/B80/CRAB-APPLES.md) | [Rows](results/rows80.json) | [B80](results/original80.txt) |
| [B80 · Which dial ran?](../four-holdouts/MAP.md) | [Differ](cards/which/CRAB-APPLES.md) | [Rows](results/which.json) | [B80](results/original80.txt) |
| [B81 · The first slip](../first-slip/MAP.md) | [Match](cards/B81/CRAB-APPLES.md) | [Rows](results/rows81.json) | [B81](results/original81.txt) |
| [B82 · One corner](../one-corner/MAP.md) | [Match](cards/B82/CRAB-APPLES.md) | [Rows](results/rows82.json) | [B82](results/original82.txt) |

The eight mathematical comparisons run 653 requests including changed or malformed inputs. The software comparison records 108 probes after 36 build commands. The resulting nine cards count seven basket IDs. The Python/Rust corner checks for B76, B77, B78 and B82 share the same Rust source bytes. The four comparison outputs contain 233,472 corner labels per build and order including repeated inputs and controls. New [cuts.rs](reader/cuts.rs) checks 8,320 retained subsets with three minors of a matrix. The [Python comparison](compare.py) evaluates the line products and reconstructs conics by integer elimination. Both rely on the same measurement convention and chosen tilt. Their match does not prove the slope bounds or any hardware claim.

## Replay

Run from this folder in the complete kit. The interactive page works by itself. The Python examples require the sibling typed JSON helper. Use Python 3.12, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 with Stdlib and rocqchk, Rust and Cargo 1.99.1 with the locked num-bigint dependencies cached. Keep LF endings. Temporary build directories are separate except in the named control.

~~~sh
python3 -B build.py
python3 -B test_desk.py
python3 -B paired.py --sources
python3 -B middle.py --sources
python3 -B paired.py --dual --mutate
python3 -B middle.py --dual --mutate
for trial in 76 77 78 79 80 81 82 0
do
    python3 -B compare.py "$trial" --check
done
python3 -B which.py --check
~~~

The 0 entry is the added wall comparison. The [core](paired.py) and [middle](middle.py) scripts also accept --lean-only or --rocq-only. Build logs include generated-file checks and mutations. No network access is needed with the specified dependencies in place.

## Unresolved

How little side information would do the same job if the positions of the old choices also had to travel? Which conclusions survive more realistic clock errors?
