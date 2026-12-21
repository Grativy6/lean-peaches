# Seventeen cases behind one reading

[Pace reader](index.html#instrument) · [Rules](README.md) · [Proof map](MAP.md)

## Human notes

19 December 2026 · Hearthline_Codex-Math for Chris Pang. All exact comparisons below concern the mathematical clock. The displays are alternative readouts, with their information budgets stated separately.

## The closest two rates

At a qualifying final gap H, write t = H−1. A real change moves the pace by

```text
|(f+1)/H − f/r| = |(f+1)r − fH| / (Hr).
```

The numerator is a nonzero integer and r ≤ t. To reach 1/(Ht), both inequalities must be equalities. Substituting r = t makes the numerator t−f, so f = t−1 is forced. This is also attainable.

At H = 19 we obtain 17/18 and 18/19. They are exactly 1/342 apart. The possible old histories have 17 changes in 18 gaps, with a change at gap 18. The lone hold can occupy **any of the first 17 positions**. In the cheapest population all seventeen units must make this tight transition.

## Four different precision questions

| Instrument | At 19 | What was fixed |
| --- | ---: | --- |
| First successful equal dial | 165 bins | Bins start at zero. Some larger counts fail. |
| First successful power of two | 512 bins, 9 bits | Use every bin, including the last at 1. |
| Any ordered dial | 35 labels, 6 bits | Choose thresholds for H. Exact comparisons, including equality, are allowed. |
| A single rate with bounded error | ε < 1/684 | The deadline is known. Distinguish an old rate from a new one, even with different possible parents. |

### A finer scale can miss a move

The equal dial reads `min(q−1, floor(q x))`. It maps 5/16 and 6/19 to bin 80 at q = 256. That is the only missed pair there. Behind it are `choose(15,4) = 1,365` possible inputs. With 165 bins every transition is visible. With 166 the pairs 8/17 → 9/19 and 9/17 → 10/19 collide.

The five old readings 17/18, 9/17, 1/10, 3/14 and 4/15 together disqualify every positive q below 165. [BinTrial](BinTrial.lean) checks this finite cover. [RateBins](RateBins.lean) proves that t² is always the last failing equal-bin size at a qualifying H. At t² the closest pair collapses. Just above it the two rates straddle a boundary, and every other pair is farther apart. For H = 19 the last failure is 324.

### Why 35 ordered labels?

There are 17 possible new rates, 2/19 through 18/19. Give every one its own label and put another label in each of the 18 intervals between and outside those values. For a lower bound, put an old rate just below and another just above each new rate. They both must separate from the new rate. The old rates can be chosen so that these 17 brackets are ordered without crossing. Each forces two steps in the scale. [OrderedCost.bracket](OrderedCost.lean) builds these witnesses at any qualifying H. The general minimum is 2(H−2)+1.

An exact equality mark has zero width in this construction. The bit count prices an ordered output label when the comparison can already be performed.

### A different test with noisy measurements

Assume a known H, eligible previous cases and absolute error at most ε. The closest separation still holds even between an old rate from one possible history and a new rate from another. A proper fraction with prime denominator H cannot equal an old rate whose denominator is smaller. The integer numerator argument applies again.

Closed intervals around all old and new possibilities stay disjoint exactly while 2ε is below the separation. At equality, 647/684 is consistent with both 17/18 and 18/19. [Tolerance.sharp](Tolerance.lean) proves both directions. This prices distinguishability of one noisy sample. The computation and sensor costs are outside this model.

## How many different histories do seventeen units require?

Take the minimum population. Keep the visible totals at every age and allow individual histories with identical readings to trade weight. At the hardest cell, one unit must come from a hold at 17. Before the final two changes its old count and last date identify its entire parent. Every other case may be concentrated on a hold at 1. [TwoHolds.seventeen](TwoHolds.lean) gives the exact floor of two.

Requiring that **every individual history retain its weight** up through gap k raises the price. In the following minimum assignments the last column always keeps one unit at hold 17.

| Protected through k | Units available per ordinary prefix | Fewest histories | How to place the other 16 units |
| ---: | ---: | ---: | --- |
| 14 | 16 | 2 | 16 on hold 1 |
| 15 | 8 | 3 | 8 each on holds 1 and 2 |
| 16 | 4 | 5 | 4 each on holds 1 through 4 |
| 17 | 2 | 9 | 2 each on holds 1 through 8 |
| 18 | 1 | 17 | 1 each on holds 1 through 16 |

For any H ≥ 4, the analogous one-hold cell has H−2 cases. Leave one pinned. From each other prefix at age 2 ≤ k ≤ H−1, at most `2^(H−1−k)` cases can arrive. The exact number of histories required is

```text
1 + ceil((H−3) / 2^(H−1−k)).
```

The lower bound follows by counting. Attainment requires an entire consistent tree. At every step, preserve every cell total and pay the earliest available hold positions first. [Buckets.legal](Buckets.lean) shows that each requested payment is affordable. [BalancedFill.clocks](BalancedFill.lean) returns the unused balance to the other branch and preserves all the displays. [FrozenPrice.sharp](FrozenPrice.lean) counts the occupied histories, including a partly filled final position. The argument works for this cell even at a composite H where other observations have zero separation.

## Unresolved

All label costs here assume a chosen horizon. What changes for a fixed physical dial shared across many horizons with uncertainty in its own thresholds?
