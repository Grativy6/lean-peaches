# The seventeenth block

[Try it offline](index.html) · [Why it works](ARGUMENT.md) · [Proof map and replay](MAP.md)

## About this study

23 December 2026 · Christopher D. Pang with Hearthline. This study uses the original fixed-width rule for labeled runs. It separates a failed comparison from a complete answer.

## One new warning

There are n labeled runs. Up to k of them may change. Each possible set of changes needs its own report. All larger sets share one additional report for overflow. A **hit** is a row where reserving this possible report raises the minimum width by one bit.

**At 137 swaps the only hit is 275 runs.** All natural run counts are covered. The [combined theorem](Through137.lean) covers every odd allowance from 1 through 137.

| Allowed changes | Every winning run count |
| --- | --- |
| 1 | 2ᵇ − 1 for b ≥ 2 |
| 3 | 7 and 23 |
| Odd k from 5 through 137 | 2k + 1 |

The previous joint result ended at 63. This adds 37 complete odd cases. The result at 137 can also be read [on its own](All137.lean).

## What broke?

Try **Break the rule**. Combine blocks of eight and leave one final place. Compare the two counts for rows 8x − 1 and 8y − 1 after multiplying each by the other row’s multiplier. The first sixteen blocks have a predictable low bit in every indicated reference class. Then 17 × 8 + 1 = 137.

At x = 1 and y = 33 the predicted number of trailing zeros is eight. The actual number is ten. Move along the same class. The delay changes. The [comparison proof](SharpCut.lean) explains why a single pair reveals whether this first prediction will work for every pair with the same ending. Exactly two of the nine indicated odd endings are late at 137.

## What settled the answer?

Try **137 witnesses**. Every displayed row passes the same 274-zero test. Most of the rows are impossibly large. Their low bits still constrain the answer. One set of 137 witnesses forces every possible hit to share 273 low bits with one of them. Only 275 fits in the entire permitted range.

At 91 and 123 swaps the search supplied two fewer witnesses than the degree. A [separate quadratic check](TwoPairs.lean) accounts for both gaps. In **The odd cases**, compare 91, 123 and 137. All three have a single winner.

## Unresolved

The proof covers odd allowances through 137. It gives reusable tests for larger allowances. A uniform classification for every odd allowance, and an effective general stopping rule for the remaining even cases, are still open. The constructed lists give sufficient evidence. Their sizes are not claimed to be minimal.
