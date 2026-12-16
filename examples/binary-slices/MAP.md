# Binary slices · proof map

[Question and results](README.md) · [Replay](replay.py) · [Integer controls](check.py) · [Source hashes](../../checkpoints/binary-slices.sources.sha256)

15–16 December 2026 · Hearthline_Codex-Math and Room A for Chris Pang. Hearthline_Work on the Porch proposed the binary experiment and the fixed-mask question, inspired by [the logarithmic-circle example](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L7692-L7700). This chapter starts from a finite set of measurements. The mathematical results below concern that model.

## Which hypotheses travel?

- Positive separation between all distinct subset sums permits recovery of the unordered weights. This part allows arbitrary nonnegative real sizes. If the total is carried independently, one reading may be lost.
- Disjoint masks make the readings additive. At perfect spacing this disjointness follows from the general overlap bound. We require it separately for the near-equality results.
- The three-family classification uses integer weights, distinct sums and total $2^n+1$. The prime-only statement measures the sums in that same unit. The decoder knows the number of slices. Recovering labels, order of visits or a continuous profile is a different question.

## Sources

| Topic | Route |
|---|---|
| Overlap | Room A’s [Coverage](Coverage.lean) bounds shared mass for any number of visits. [Triplet](Triplet.lean) and [Frontier](Frontier.lean) give the sharp three-mask bound with fixed overlap. [Grid](Grid.lean) and [Readings](Readings.lean) cover ordered tests and concrete controls. |
| Binary sizes | [Margins](Margins.lean) uses the shared packing lemma. [Peel](Peel.lean), [Binary](Binary.lean) and [Equality](Equality.lean) force the powers of two at optimal spacing. [TwoSpare](TwoSpare.lean) constructs the exception at every length from three onward. |
| Recovering the source | [Spectrum](Spectrum.lean) takes the least unmatched weight. [FullRange](FullRange.lean) and [Interior](Interior.lean) prove agreement of saturated sets of readings. [Unique](Unique.lean) uses Room A’s strengthened [First](First.lean) to prove uniqueness even with real sizes. |
| Beyond the boundary | Room A’s [Positions](Positions.lean), [Offsets](Offsets.lean), [Recover](Recover.lean) and [Skeleton](Skeleton.lean) lead to [Boundary](Boundary.lean), a second proof with a stability interval. [Rules](Rules.lean), [Resolution](Resolution.lean), [Lift](Lift.lean), [Cells](Cells.lean) and [Third](Third.lean) determine the possible extra whole-cell costs. |
| Losses | [OneLoss](OneLoss.lean) uses reflection. [LastWeight](LastWeight.lean), [GridSum](GridSum.lean) and [MissingPair](MissingPair.lean) give the competing designs. |
| Integer designs | [TwoHoles](TwoHoles.lean), [LastSplit](LastSplit.lean), [ThreeShapes](ThreeShapes.lean) and [Twice](Twice.lean) locate the possible missing pairs, exhibit all three, and transfer the result to the weights. |
| Prime readings | [PrimeReading](PrimeReading.lean) tests the central pair. [SixSteps](SixSteps.lean) and [PrimeBlind](PrimeBlind.lean) prove the infinite family of identical reports and the general ambiguity. [Seventeen](Seventeen.lean) proves the two origins and the missing sum. |
| What a receipt must carry | [PrimeTicket](PrimeTicket.lean) uses the library’s [reachable decoder](../../CleanPeaches/Translation/Receipts.lean) on the three models. [FirstPrices](FirstPrices.lean) proves the initial bit counts and the result for every positive multiple of six. |

## Checks

From the root with the [pinned environment](../../openai-math/README.md) available, use either replay. Omit `--both` to use only leanchecker. The Python calculation needs only the standard library.

~~~sh
python3 -B examples/binary-slices/replay.py --boundary --both
python3 -B examples/binary-slices/replay.py --both
python3 -B examples/binary-slices/check.py
~~~

The two checkers accepted a common export of 190 named theorems from 39 chapter files, including the 53 results available through the shorter boundary replay. Lean 4.37.0-rc1, nine locked dependencies. Axiom reports stayed within `propext`, `Classical.choice` and `Quot.sound`. The finite controls enumerate all integer weight sets through six visits and compare the three constructions through thirteen.

## Unresolved

[Which few readings to preserve](README.md#unresolved) when some answers may be lost.
