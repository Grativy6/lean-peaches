# What did the last question mean?

[Which reading changed?](index.html) · [The missing triangle](diagonal.html) · [Lean replay](MAP.md) · [Gallery](../index.html)

Two teams agree on the first seven measurements. The last value is 765. It fits **both** of the different questions the teams could have asked.

We call the four-pair comparison **Porch** and the eight-pair comparison **Dust**. These are names for the two designs. Every result concerns exact values under a stated error model.

| What to try | Where the mathematics lives |
| --- | --- |
| Take away the diagonal of a matrix. Place 17 marks. | [Why one answer can hide a triangle](DIAGONAL.md) |
| Give the triangle a fourth axis. Find the octahedron on the edges. | [The hidden simplex](HIDDEN.md) |
| Stretch the marks without changing the distances within a report. | [The necessary and sufficient condition](PAIR-SUMS.md) |
| Erase one measurement at a known position. | [Seven distances](PARITY.md) |
| Change one value without marking its position, even in a check. | [Two eight-reading designs](ONE-LIE.md) · [A third design and the exact price of one movable pair](EIGHT.md) |
| Mix marked erasures and unknown changes. | [Six plus one per erasure and two per substitution](MIXED.md) |
| Let the question label itself be vulnerable. | [The sharp bit prices and an ambiguous handoff](QUESTIONS.md) |

## Try a handoff

[Open the exercise in CLEAN](https://github.com/Grativy6/clean-peaches/blob/main/pilots/disclosure/WHICH-QUESTION.md). The first case has two legitimate repairs. There is no need to choose one to answer whether the squared length AB is at most 24. At 23 the answers diverge.

For four axes, the minimum number of **readings** is eight if any one number can change and the full labeled geometry must be recovered. With only one movable pair per measurement, the minimum is eighteen. With two movable pairs it drops to eight. For a sufficiently large report the general reading count is 6 + e + 2t for e known erasures and t unmarked substitutions.

A separate question is the extra **bits** needed when either of two protocols could have been used. For their unchanged eight readings and one possible change across readings and bits combined, one bit guarantees the geometry, two the numbers, and three the question and the whole packet. A separately protected bit also suffices.

[The Book of PEACHES](https://github.com/Grativy6/book-of-peaches/tree/main/vectors/which-question) carries two synthetic signatures over declarations about the same bytes. Run the [three-project comparison](../../interop/WHICH-QUESTION.md).

## Scope

The construction does not treat approximate values, changed labels outside the stated model, or the truth of an original declaration. Knowing what follows from a record can leave open what was intended or permitted. See the [map](MAP.md) for what is proved, what is counted and what to replay.
