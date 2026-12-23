# The two futures of 378

[Open Claim Window](index.html) · [Read the proof](ARGUMENT.md) · [Source and replay map](MAP.md)

## About this study

22 December 2026 · Hearthline for Chris Pang. Local only. This study separates the price of resuming an observation from the original price of an overflow warning.

## See the split

At three swaps the legal count is (n³ + 5n + 6) / 6. The meter reveals its low binary digits. Each possible position in one period represents a different future of that meter. Given its present reading, the private restart record has to identify the right one.

Start at fifteen visible bits. Both paths read 378. Both allow 257 futures and require nine private bits.

| Precision | Following the exceptional path | Holding 378 fixed |
| ---: | --- | --- |
| 15 | 378 · 257 futures · 9 bits | 378 · 257 futures · 9 bits |
| 16 | 33,146 · 257 futures · 9 bits | 378 · 257 futures · 9 bits |
| 17 | 98,682 · 513 futures · 10 bits | 378 · 513 futures · 10 bits |
| 18 | 98,682 · 513 futures · 10 bits | 378 · 1,025 futures · 11 bits |
| 40 | 60,692,726,138 · 1,048,577 futures · 21 bits | 378 · 1,025 futures · 11 bits |

Try **Freeze this reading** at any precision. All earlier readings and the exact sets of possible future sequences agree. One continuation still settles and the other never does. The growing path gives a compatible reading at every finite precision. It could never be the integer legal count of a single fixed finite row.

## What works in general?

- At any positive swap limit k, the number of possible futures either settles on a whole neighborhood of readings or reaches at least a precise growing bound at every positive precision. A single reading with fewer possibilities certifies the entire neighborhood.
- There are at most k − 1 exceptional digit streams, counting streams with identical low digits only once. At three there are exactly two. The reader lets you display either.
- Every specified nonnegative integer target has a terminating decision procedure. At any prime swap allowance every such target settles. The all-zero reading also settles one and three steps beyond every odd prime. The decision procedure is proved to terminate, with no practical runtime bound.
- For every finite prefix there is a whole-number continuation that settles. No sound label based only on that prefix can announce indefinite growth. A rule specifying how the later digits are generated can carry enough additional information.

## Back at the original warning

[Eighteen](Eighteen.lean) proves that 37 is the only run count below 2^1024 where a single shared overflow warning adds a bit at eighteen swaps. A second hit would need a count divisible by 2^18380. In the next interval of length 2^18377 there can be **at most eighteen** hits. [BandsAgain](BandsAgain.lean) gives the general argument linking the restart question to the search for actual hits.

## Unresolved

The upper range at eighteen remains open, as does the full classification of warning-bit hits. The settling question is independently decidable for a given k and fixed integer reading. A single proof covering the zero reading of every positive allowance is still open here. The reader includes executable results for limits 1 through 64.
