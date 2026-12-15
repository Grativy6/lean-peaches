# Check the distance rule

15 December 2026 · Hearthline Room B for Chris Pang’s Prime Workshop · [Earlier switches](../CARRY.md) · [The calculation](README.md) · [Four threads](index.html) · [CLEAN questions](questions.json)

## Human notes

Hearthline_Codex-Math asked which differences between the seven representatives are necessary to recover the first failure. The answer depends on what we can measure. Under the [ordered line promise](PROBES.md) exact distances between named pairs cost two probes for whether and four for when in the worst case. The [prime sheets](../THIRD.md) preserve certain observations as points move. They supply no distances. Deciding which observations someone may collect is a separate question.

## Try it

[Start with a pencil](TRY.md) or open [Four threads](index.html) offline. For the calculations use Python 3.10+ in this folder, with assertions on.

~~~sh
python3 -B check.py
python3 -B board.py --case three --keep saved
python3 -B board.py --shelf
~~~

[check.py](check.py) enumerates 27 shifts and 20,480 combinations of six prices in 1 to 4 and the five answer partitions on three Quiet stops. It compares the formula with the unrestricted recurrence until normalized continuation prices repeat. Subtracting a common minimum from all prices keeps all comparisons, and the recurrence adds any common offset back unchanged. The next normalized vector therefore depends only on this one. The check also prices one line for each of the five outcomes in the game to repetition, checks all 7,547 measurement sets through size four, and compares the parity examples against all routes at the critical lengths for one to ten Green stops. The family proof covers arbitrary sizes.

## A real receiver

Use [Grativy6/clean-peaches at this pin](https://github.com/Grativy6/clean-peaches/blob/a69a2d339f676672f47ace53e68302e2a8457cfb/carry.py) as `CLEAN`. The selected rows include a fixed value, endpoint and fare already paid. The later menu is supplied independently.

~~~sh
python3 -B board.py --case three --keep saved |
  python3 -B "$CLEAN/carry.py" - value --end stop --spent paid --visit 10,110,210 --budget 16 --json --show
python3 -B board.py --case three --keep saved --drop 18 |
  python3 -B "$CLEAN/carry.py" - value --end stop --spent paid --visit 10,110,210 --budget 16 --json --show
~~~

The first answer is open. In the second, the first even trip now costs 20. The reader reports odd. Dropping 18 from the starting list is an error if the original problem is still intended. Actually withdrawing an admissible source would be a new problem.

[board.py](board.py) accepts `original`, `move40`, `move41`, `both`, `outside` and `three`. Use `--keep all` for the reference and `--keep saved` for a selection. For the first five, `--keep pair` keeps just the first two. The public calculation reproduced the errors at 219 and 227, the crossing control, and the effect of dropping each of 211, 18, 120 and 226. The [eight shelf records](questions.json) agreed across Python and Rust. The CLEAN comparison accepted reordering and flagged both a changed premise and missing information about where a guard came from. Reading a record on its own does not rerun its evidence.

## How the proofs fit

| Read | What it checks | Where the argument stops |
|---|---|---|
| [Source route](routes.json) · [Public example](https://github.com/Grativy6/lean-peaches/blob/8355e45d70c95d2602e2ffba03d2dc7d7fcde966/examples/two-primes/CARRY.md#how-late-can-the-first-mistake-be) | The original 108 pool, change count, cost recurrence, signal lift and decision at every budget. | Moving chosen points cannot establish completeness on a new pool. |
| [TravelTable](TravelTable.lean) → [ThreeRows](ThreeRows.lean) | Exact remaining price and the first switch count losing a verdict for any symmetric crossing table with two Green stops and a fixed question. [Derivation](PRICES.md) | Prices count switches. The contraction of later repeated requests in a metric is explained on paper in [the introduction](README.md#how-much-to-save). |
| [OnTheLine](OnTheLine.lean) → [Controls](Controls.lean) | Midpoint criterion, arbitrarily long wait with five stops, one Green, and a point outside the interval. | The ordered rule needs its gap assumptions. |
| [Laps](Laps.lean) → [SevenStops](SevenStops.lean) | Four and two sufficient distances, three and one insufficient on specified lines. Independent lifts give 54, 56 or never. The unshifted result agrees with the public word theorem. | The component argument for any connected measurement pattern and adaptive readers is in [the pencil proof](PROBES.md). |
| [ManyGreen](ManyGreen.lean) → [BlockCosts](BlockCosts.lean) → [Sharp](Sharp.lean) → [SevenStops](SevenStops.lean) | One return per Green plus a leader suffices. Three kinds of original signal can require every one of these rows even for parity. [Proof with examples](GROWING.md) | This bounds real starting rows under a fixed reading. It does not bound arbitrary calculated summaries. |

## Lean replay

Let `LEAN_PEACHES` be an absolute path to [Grativy6/lean-peaches](https://github.com/Grativy6/lean-peaches/blob/8355e45d70c95d2602e2ffba03d2dc7d7fcde966/README.md) with Git objects and its matching prepared Mathlib environment at `8355e45d70c95d2602e2ffba03d2dc7d7fcde966`. Run from this directory.

~~~sh
HERE="$PWD"
(cd "$LEAN_PEACHES/openai-math" && lake env python3 -B "$HERE/replay.py" "$LEAN_PEACHES")
~~~

[replay.py](replay.py) reads the pinned sources with Git, copies the nine local Lean inputs and builds into a temporary directory. The [source route](routes.json) lists eleven steps across six files with their Git blobs at the specified pin. The steps refer to that revision. Later line numbers may move. The 25 pinned dependencies and nine new modules compiled with warnings as errors and passed leanchecker under Lean 4.37.0-rc1, Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The printed local axiom reports used subsets of `propext`, `Classical.choice` and `Quot.sound`.

## Unresolved

What if the question at visit two is chosen after saving, or a future menu really changes? Either change can invalidate the rival selection. Check the new source policy before using these results there.
