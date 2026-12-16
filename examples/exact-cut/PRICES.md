# What happened to the answer?

[The seventeenth cut](README.md) · [Proof map](MAP.md)

An absent number, a blank reply and a false reply call for different kinds of recovery. Here membership questions concern a single stored list. A lost entry stays absent. A blank is visible. A wrong bit can look like an ordinary answer. Replies can arrive in batches, with the next batch chosen after seeing all earlier replies.

## When one error is allowed

At six visits the three designs have the same prime report. With up to one wrong reply and no blanks, the exact worst-case prices in membership questions are

| Source | All questions fixed | One question at a time |
|---|---:|---:|
| Intact | 5 | 5 |
| Up to one entry missing | 10 | 6 |
| Up to 17 consecutive entries missing | 12 | Open here |
| Exactly 17 consecutive entries missing | 12 | Open here |

The last two rows allow different shortest menus. For a budget of **up to** 17, one can construct two sources that disagree only at 64. With **exactly** 17, the reader can drop the question at 64. [How that works](README.md#a-one-entry-window)

## General prices

Take three tied designs, $e$ visible blanks and $f$ wrong replies at most, with repeats allowed. Put $g=e+2f+1$.

- [An intact source](AfterPrime.lean) costs $e+3f+2+\lfloor e/(3R-1)\rfloor$ in $R\ge1$ batches. The fixed price is $\lceil3g/2\rceil$. The fully adaptive price is $e+3f+2$.
- [One possible missing entry](Client.lean) costs $2\lceil3g/2\rceil$ fixed or $e+3f+3$ fully adaptive. The theorem includes the tied prime report at every positive multiple of six visits.
- [One stretch with upper bound](PriceOfFour.lean) $2\le d<2m$ costs $4g$ fixed. [One stretch of known length](ExactPrice.lean) $m\le d<2m$ has the same fixed price. These source theorems assume all three candidates remain possible.

For fixed questions, answers from different designs must differ in at least $g$ positions. Otherwise blanks can cover up to $e$ differences and the two candidates can split the remaining discrepancies between their error budgets. [The converse](Targets.lean) lets several different remnants of the same original design remain indistinguishable.

## Moving a question earlier can cost you the answer

Allow one missing source entry, two visible blanks and no wrong bits. The full adaptive reader needs five questions. The fixed reader needs ten. With two batches on the six useful addresses the price is **six**.

[The first-batch classification](Postcard.lean) is particularly sharp. A winning three-question opener takes one address from each of the three natural pairs. A winning four-question opener takes two complete pairs. **No winning triple can be extended to a winning four-question opener.** With a budget of six, spending the extra question before the first answers leaves too little flexibility.

For one possible missing entry, no wrong replies and $e$ blanks, write $u=e+1$. The [two-batch price](Prices.lean) is $\lceil5u/3\rceil$ plus one when $u=1$ or $u\equiv3\pmod 6$. [The minimum number of batches](Endpoints.lean) to reach $e+3$ questions is $1+\lceil u/2\rceil$. These results use the two-address-per-pair model.

## What travels with the answers?

A decoder needs the question order. [Pairing](Pairing.lean) checks a concrete failure when a reordered question list is read with the old answers. A record of elapsed time or a plausible origin alone does not supply that correspondence.
