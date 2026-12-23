# The other count

[Open Claim Window offline](index.html) · [Argument](ARGUMENT.md) · [Proof map and replay](MAP.md)

## About this study

22 December 2026 · Hearthline for Chris Pang. The allowance is k and the number of labeled runs is n. Every subset of at most k changes must be reportable exactly. Every larger subset shares one overflow symbol. A **hit** means adding the warning increases the optimal fixed width by one bit.

## Start at seven swaps and row 27

The last binomial term is 888,030. The true sum is 1,285,624. The size estimate permits 444,014 consecutive integers.

The nonnegative reference rows 0 through 7 leave exactly two possible answers, **989,614** and **1,285,624**. The first backward check at −1 still accepts both. At −2 the reference value is −4. After scaling by 420, the true count and the reference both give remainder 2 modulo 29. The rival gives 20.

Negative inputs here are polynomial evaluations. The experiment still has 27 actual runs.

## The clocks agree much too late

At this row all usable modular clocks require the exponent to be **565 modulo 660**. The row can afford only exponents 15 through 25. The last binomial term narrows that to just 20. Looking in reverse, the binomial bracket places exponent 20 at row 26. The 565 bracket gives row 6,704,088,313,500,305,334,978,617. Lean rules out a hit there too.

The genuine exceptions at (2, 90) and (3, 23) survive both searches. The [all-row equivalence](Quotes.lean) decides every supplied pair of natural numbers k and n. The [reverse search](ByExponent.lean) uses at most one candidate per exponent. At odd k ≥ 3 a complete search needs k(2k − 3) exponent trials beyond the known halfway case, each with 2k − 1 binary decisions to find its possible row. The later checks are additional work.

## Two kinds of ambiguity

The public record consists of scaled remainders. Public parameters include the allowance, row and reference range. One question asks how many different counts in the permitted size interval could agree on **any** receipt. Another asks how many agree on the **actual** receipt.

At 42 swaps and 137 runs, through reference −4, the worst case needs 17 labels or five bits. The actual record admits 16 possibilities or four bits. One more reference settles every count in the interval.

| With references 0 through k only | 16 swaps | 17 swaps |
| --- | ---: | ---: |
| First row studied, n > 3k | 49 | 52 |
| Rows where some two counts agree | 137 | 482 |
| Rows where the true count has a rival | 137 | 481 |
| Only row where the two questions differ | None | 83 |
| Last ambiguity, both questions | 3,136 = 56² | 14,161 = 119² |
| Always unique by the simpler bound from | 3,420 | 14,458 |

[Lean proves the table](CensusPrice.lean) over all rows in the stated range, including the infinite tails. These are exact-count collisions. Neither the table nor the shared remainders alone imply additional hits. The two squares are checked endpoints for these particular allowances.

## Unresolved

The general per-row decision still leaves the infinite search for exceptional even rows open. In particular, the last exact-count collision at 16 does not settle whether 33 is the only hit there. The universal odd uniqueness question from five up is also open.
