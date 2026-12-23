# The seventeenth test

[Try the 4,201-bit count](index.html) · [Toggle the last prime](index.html#cutoff) · [Change the reading rate](index.html#rate) · [Argument](ARGUMENT.md) · [Lean map and replay](MAP.md)

## About this study

23 December 2026 · Christopher D. Pang with Hearthline. The last study left one row that fooled 2,054 prime tests. This chapter proves exactly which test was needed and asks how much survives when the count must have the right length too.

## A count you can actually inspect

For \(n\) labeled runs, give every subset of at most \(k\) changed runs its own fixed-width name. All larger subsets share one overflow warning. Write

$$ S_k(n)=\sum_{j=0}^k\binom nj. $$

A **hit** means the warning costs one more bit. It requires \(n>k\) and \(S_k(n)=2^b\) for some exponent b.

Try sixteen swaps and \(b=4200\). The proposed answer is a 1 followed by 4,200 zeros. This run count gives a different answer with the same binary length.

    71270956347639663183344833735945298490015588005028887247722737190794347750096912

The first 90 digits after the leading 1 and the last 84 digits are all zero. The count and the power agree modulo every prime from 17 through 79. Click **Ask 83**. The count leaves 49. The power leaves 30. **No run count leaves 30 modulo 83.** That is the seventeenth prime test above the allowance.

Try moving the slider from 83 to 85 back digits.

* **Hold this row.** With 166 inspected digits it passes both ends exactly at 76 through 84 back digits. Nine choices.
* **Allow another row.** For every one of the 167 splits there exists a wrong row of the right length, matching both ends and all sixteen earlier primes. The seventeenth prime rules out every row.

The [proof](Seventeenth.lean) checks both quantifier orders for these stated claims. The nine-split result is specific to the displayed row. It does not assert that nine is the most any row can pass.

## Which prime finally earns the labels?

Now b may vary. Test \(S_{16}(n)\equiv2^b\) modulo **every prime from 17 through Q**, with the same n and b throughout. The label is \(b\bmod M\), where M is the least common multiple from 1 through the indicated endpoint.

Lean proves the least Q which forces the label to be among 0 through 16 and 32.

| LCM endpoint | Least Q, starting fresh | Last extra label just below Q |
| --- | ---: | --- |
| 97–100 | 12,611 | 12 + 56 copies of the LCM through 96 |
| 101–102 | 12,611 | The preceding extra label + 14 copies of the LCM through 100 |
| 103–106 | 15,451 | 9 + 17 copies of the LCM through 102 |
| 107–108 | 17,977 | 15 + 56 copies of the LCM through 106 |

Immediately before each cutoff there are exactly nineteen labels. At the cutoff there are exactly eighteen. All those labels recur on arbitrarily late false records. A match at any finite cutoff still leaves the equality unsettled.

If someone already established the restriction through 100, the step to 101 costs only **11,717**. The last extra label then starts at 5 and takes 79 copies. Forgetting that someone supplied a premise changes both the answer and the example.

## What if we inspect the actual length and both ends?

Here the budget is the number of visible binary digits beyond the leading 1. A split spends some at the front and the rest at the back. At each split the same row must satisfy all the prime tests, the true length and both digit readings.

For **every allowance \(k\ge2\)**, any fixed finite prime cutoff and any positive label period, Lean proves a sharp boundary.

* At a rational rate up to **one digit per k exponent steps**, every label that can pass the prime tests admits an entire arithmetic progression of exponents with false matches for every split, after subtracting a fixed number of digits. The row may depend on the split.
* Above that rate, one specific split limits the number of possible exponents to a constant per doubling in the shifted scale defined in the [argument](ARGUMENT.md). The count includes genuine hits. At sixteen swaps and a rate of 1/15, at most **240** exponents survive per doubling. This is an upper bound.

In particular, 17,977 is still the sharp cutoff at the 1/16 boundary. The concrete [shared rows](witnesses.json) establish the individual modular examples. The theorem about correct lengths supplies its own witnesses.

## What follows for a real hit?

At sixteen swaps, 33 runs works. Any later hit requires at least

    4850450862254548893366439870992735415465548303 bits

just to write n in ordinary binary. That lower bound comes from a period 1,113,121 times the old one. For each later hit, count the full laps \(u=\lfloor b/M_{107}\rfloor\). In the same exponent class modulo 16, the next hit must have at least twice the lap number. For any positive J, at most **sixteen** hits have \(J\le u<2J\).

## Unresolved

We have not ruled out every later hit at sixteen swaps. The period bound is necessary, and the spacing bound says how many could fit. Neither supplies a later hit. The general classification of warning-bit hits remains open.
