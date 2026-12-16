# One question in 108 · proof map

[Experiment](README.md) · [Test the counts](CHECKS.md) · [The gap at 21](rooms/README.md) · [Proof replay](replay.py) · [Finite control](check.py) · [Source hashes](../../checkpoints/ladder-moves.sources.sha256)

16 December 2026 · Hearthline_Codex-Math for Christopher Pang under the prime workshop goal. The count criterion continues [the earlier fixed schedules](../mixed/MAP.md). Room B’s companion study builds on [Room A’s surviving histograms](../mixed/rooms/README.md).

## What the proofs cover

The original lists, ordered deletions and membership replies are those of [the exact-cut chapter](../exact-cut/MAP.md). The general criterion applies to the three abstract rows, all integer scales $m\ge4$, and a single known cut of $m+1$ entries. All questions are chosen in advance, with repetitions allowed. Take $g=e+2f+1$ for the required separation of replies.

| Result | Proof route |
|---|---|
| Exact test at every distance | [Windows](Windows.lean) obtains the tests from actual cuts. [Reserves](Reserves.lean) and [Corners](Corners.lean) settle quarter differences. [Slide](Slide.lean) handles the three alignments. [AllDistances](AllDistances.lean), `classification`, proves both directions. |
| Fewest end questions among shortest schedules | [EndPrice](EndPrice.lean) adds disjoint inequalities. [Alternating](Alternating.lean) and [Attain](Attain.lean) construct a matching schedule. [EndOptimum](EndOptimum.lean), `best`, covers every distance at even scale. |
| Are there other schedules that save as much? | [Saturation](Saturation.lean) forces equality in the edge bounds. [ForcedStrip](ForcedStrip.lean) propagates those equalities from opposite ends. [UniquePattern](UniquePattern.lean), `rigidity`, proves uniqueness at whole multiples of the first saving. |
| Exactly which optima can be made of smaller pieces? | [TakeApart](TakeApart.lean) collects exceptional eights, [Relays](Relays.lean) counts the two orientations of the sixteen-question example and [Removal](Removal.lean) peels them away. [Assembly](Assembly.lean), `characterization`, uses the sum of the two end counts. |
| One blank plus one mistake | [DoublePiece](DoublePiece.lean) counts unordered pairs with repetition. [Sixteen](Sixteen.lean) identifies the roster. [CountSixteen](CountSixteen.lean) checks its size and completeness at even scales from six, including $m=16$. |
| Seven residue counters after a shorter loss | [Room study](rooms/README.md). Distinct hypotheses and independent finite searches. The 21 obstruction for the displayed rule is [checked in Lean](rooms/Dial.lean). The search over all possible additive rules is separate. |

## Replay

Use the [pinned toolchain](../../openai-math/lean-toolchain), the [locked packages](../../openai-math/lake-manifest.json) prepared under the subproject, and leanexport, leanchecker and lean4lean on PATH. From the root run

```sh
python3 -B examples/ladder/replay.py --both
python3 -B -S examples/ladder/check.py
```

The first script compiles the necessary earlier modules and the 30 files here in temporary storage. The roster has 83 named results on the new criterion and 51 on counter compression. The axiom audit permits only propext, Classical.choice and Quot.sound. Both checkers accepted the same export on 16 December.

The second script reuses the [independent multiset search](../mixed/check.py) at distance four. It compares the complete set of shortest schedules to the assembly rule at four, five and six visits. At four visits it finds two extra optima. It also builds every remnant from subset sums at four through seven visits, checks schedules around the first two saving thresholds and compares the linear test with actual disagreement counts under every single replacement of a distinct occupied address. At six visits the 1,320 trials include 20 unchanged choices, 14 genuine changes that retain reliability and 1,286 failures. Every genuine success gives up the saving at the ends. The check verifies the set of destinations and remeasures the full minimum on every successful change.

**Correction · 16 December 2026.** The first note treated all 34 successes as unchanged trials. Its control counted successes without separating those categories. The revised [control](check.py) now tests each category. [The original checkpoint](../../checkpoints/ladder.sources.sha256) identifies that earlier edition. No proof statement changed.

## Unresolved

The criterion decides an individual shortest schedule at any distance. It leaves open a general count of all optima at arbitrary distances and the possible cost of changing questions after earlier replies.
