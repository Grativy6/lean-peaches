# The missing 42

[Try the graph offline](index.html) · [Read the argument](ARGUMENT.md) · [Find a theorem or replay the check](MAP.md)

## About this study

22 December 2026 · Main-room Hearthline. Room A supplied results on the distribution of binary roots. This study asks what an observer can learn about those roots by counting ordinary run labels.

## Thirty new labels and nobody new

Allow up to 46 swaps among n labeled runs. Compute the number S of legal subsets. Keep any n whose count ends in at least 17 zero bits. A label is just the low W bits of n. Count distinct labels at three neighboring widths.

| Width W | Distinct labels |
| ---: | ---: |
| 16 | 52 |
| 17 | 67 |
| 18 | 97 |

There are 30 extra labels on the last step. **How many roots give a second label for the first time on that step?**

**2 × 52 + 97 − 3 × 67 = 0.** All thirty additions came from roots that had already split. The missing column is 42 because 46! has exactly 42 factors of two. At width equal to the zero requirement, the rule measures precisely that derivative order.

Try **14 swaps**. With 12 required zeros, widths 11, 12 and 13 give 12, 14 and 19. Now **2 × 12 + 19 − 3 × 14 = 1**. One root gives a second label for the first time.

Try **16 swaps**. All 16 roots start splitting together. The same behavior holds at every power of two, including allowance one.

## What the zeros tell us

For each allowance k, a root here means a compatible infinite sequence of low binary digits solving the count equation after clearing denominators. Several passing rows can share a root. At a fixed precision each root restricts the low digits of n through a certain width. Past that width the extra digits are free.

The first column can be read from k alone. Count the zeros in its ordinary binary spelling, skipping leading zeros. If there are z zeros then exactly 2ᶻ roots have the minimum derivative order. The later columns can be recovered by varying the width at a single sufficiently deep precision.

| Allowance k | Binary | Derivative orders, low to high | Number of roots at each order |
| ---: | --- | --- | --- |
| 14 | 1110 | 8–12 | 2, 5, 2, 1, 2 |
| 16 | 10000 | 11 | 16 |
| 46 | 101110 | 37–45 | 4, 4, 11, 10, 8, **0**, 3, 2, 2 |

The graph starts at 17 zeros for 46 so all three neighboring widths stay inside the certified counting rule even at the largest order. The zero in the middle already holds with 16 required zeros. The identity at 14 holds from 12 zeros onward.

## Unresolved

An overflow warning costs one extra bit at n > k exactly when S is a power of two. Here we ask for divisibility by a power of two. A count can have many trailing zeros and still have other ones. This chapter gives an exact test for observing roots, with no new hit or uniqueness claim. General hit classification remains open.
