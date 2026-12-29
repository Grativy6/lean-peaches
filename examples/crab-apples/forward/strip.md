# The 409th address · Which route did we price?

[The original guarantee](../../../examples/shorter-reader/README.md) · [#068](cards/068/CRAB-APPLES.html) · [Full table](results/068.tsv) · [Try the numerical guide](../index.html#068)

## Human notes

28 December 2026 · Christopher D. Pang with Hearthline. This is an experiment about the reader already chosen in #068. The proof’s zigzag layout remains intact.

## Try this pair

Put labels 0 and 16 at the lowest cap, nine distinct addresses each over seventeen turns. All other labels may use seventeen. Sixteen joins are available. Each of the two labels must be shared eight times, so between them they must take every join. A middle row covering all labels has different labels at its two ends. The shared labels therefore alternate. There are only two possible orders.

The strip begins with 1 through 16. Next come eight repetitions of the same 49 slots, each containing 0 through 16 twice, then 1 through 15. End with a final zero. This is exactly the earlier 409-slot strip, with addresses 0–408.

Start with a zero at address 16. The specified layout waits until address 49 to use label 16. **Address 32 already says 16.** All labels occur in the closed interval 16 through 32. Choosing the earlier join gives the next row at least as many options.

| Saturated labels | Prescribed last address | Earliest low-first | Earliest high-first |
| --- | ---: | ---: | ---: |
| 0 and 1 | 408 | 408 | 392 |
| 0 and 16 | 408 | 391 | No fit |
| 15 other pairs | 408 | 408 | 408 |
| 119 other pairs | 408 | 408 | No fit |

A prefix ending at address 391 contains 392 slots. The saving here is **17**. The other exceptional pair saves 16.

## Why the earliest join is safe

For a prescribed next endpoint label, walk along the strip until the interval contains every label and ends on the requested one. Choosing the first such endpoint cannot harm the next interval. Any later choice of the same label could be replaced by this earlier one. The next interval would only grow. Its first representative is the new endpoint, and its other required endpoint has a different label. For the final interval no outgoing label is prescribed.

[Python](tracks.py) constructs the placements and checks all caps. [Rust](tracks.rs) considers all possible predecessor positions. For each potential ending it records the latest occurrence of every label. A start works precisely when it comes no later than the earliest of those latest occurrences. The readers compare both alternative orders as well as the original layout.

In each [table row](results/068.tsv) the first two integers give the lower and higher labels. The reply contains three blocks of 17 integers. Each block gives sixteen boundary addresses and the final occupied position. The blocks are the original, earliest low-first and earliest high-first. A block of −1 means there was no complete layout in that order.

## Unresolved

The remaining 134 saturated pairs still use all 409 addresses in this comparison. The experiment cannot lower the earlier uniform bound. Could a different permanent strip improve every tight case at once?
