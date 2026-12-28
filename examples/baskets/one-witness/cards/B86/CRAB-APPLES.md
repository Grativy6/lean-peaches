# B86 · Five or more

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Map](../../../five-or-more/MAP.md) · [Record](../../results/rows86.json)

## Can clocks of different lengths still print the intended positions?

184 schedules, one to 101 readings and selected precisions through fifteen. Rescale fractions and try invalid orders.

| Reader | Method |
|---|---|
| [Python](../../compare.py) | Intersect the original two moving lines and round rational coordinates. |
| [Rust](../../../five-or-more/reader/design.rs) | Use the expanded quadratic numerators and denominator in arbitrary precision. |

**Shared inputs** · Same clock positions and decimal units. Each request has a single precision.

**Match** · 224 queries · 13 expected rejections · two orders and two builds.

The reader handles shorter schedules too. Printing a schedule successfully says nothing by itself about whether the reports force a hyperbola.

Flip byte 4 counting from zero in reply 1 counting from one. The comparator has to locate the altered reply.

**Boundary** · The five-reading, seven-place minimum is a theorem about freely chosen designs. A fixed clock can lose its guarantee.

The program checks finite cases. Each theorem has its own inputs. See FiveOrMoreExactLaw in the [statement inventory](../../../five-or-more/common/FiveOrMore.terms).

[Earlier programs](../../results/program86.txt) · [Integer and Rocq](../../results/paired86.txt) · [Lean real geometry](../../results/real86.txt)

From one-witness run `python3 -B compare.py 86 --check`.

The digest covers compact, ordered JSON pairs of requests and expected replies. See the reader for field order, lengths and payload digests.

`a68ad3d8864f5898c349b145a02eb961579640ba7df888dae70434466dfb816e`
