# Which primes do we need in row 210?

[The route question](PAIRING.md) · [Six questions](prices.json) · [Run the integer scan](pascal.py) · [Proof map](../MAP.md) · [The first break at 820](../../prime-frontier/README.md)

Pick up to $k$ inside entries of Pascal’s row 210. Did their gcd reach one? We want a short **fixed** list of primes. Answer no if at least one listed prime divides every chosen entry. Otherwise answer yes. The empty list of entries has gcd zero, so with no columns chosen we still need one prime.

A prime badge now has a job. For each prime, make a report that needs all the columns where it **fails** to divide the entry. Selecting a column removes that name from supply. Exactly the primes still dividing every selected entry keep a working route. Each report carries the value 1. All we need is whether any report survives.

There are 46 potential primes through 210 because every entry divides $210!$. Complementary columns have identical values, leaving 105 distinct positions to check. If every column admitting one prime also admits another, we can replace the first with the second for this question. The thirteen maximal supports are

**2, 3, 5, 7, 11, 13, 19, 23, 29, 41, 67, 103, 199.**

**[The theorem](PriceTable.lean)** gives the minimum sizes **1, 2, 3, 6, 10, 12, 13** at budgets zero through six. Thirteen suffices from then on. [Exactly 36 sequences](ThirtySix.lean) attain every minimum without ever dropping a label.

## One more column

The [finite Python scan](pascal.py) computes the following counts on **all 46 primes**. Each row concerns all requests through that many columns, including shorter ones. The last column counts sequences of minimum lists through this stage with no deletions.

| Up to | Distinct prime sets reached | Minimum labels | Optimal lists | Growing sequences |
|---:|---:|---:|---:|---:|
| 0 | 1 | 1 | 46 | 46 |
| 1 | 106 | 2 | 9 | 18 |
| 2 | 3,287 | 3 | 2 | 12 |
| 3 | 30,772 | 6 | 1 | 12 |
| 4 | 93,677 | 10 | 7 | 12 |
| 5 | 129,664 | 12 | 9 | 108 |
| 6 | 134,176 | 13 | 1 | 36 |

## What the extra label buys

The unique six-prime list for three columns is **2, 3, 5, 7, 19, 41**. Columns 2, 5, 7 and 39 get past all six. Their gcd is 11.

At four columns nine primes are forced. These witnesses have gcd equal to the prime in the first column. Dropping that prime defeats every alternative list, regardless of what else is on it.

| Required prime | Inside column indices |
|---:|---|
| 2 | 1, 7, 30 |
| 3 | 1, 7, 80 |
| 5 | 1, 7, 18 |
| 7 | 1, 2, 30 |
| 11 | 2, 5, 7, 39 |
| 13 | 3, 7, 77, 80 |
| 19 | 2, 30, 56 |
| 23 | 4, 39, 56, 80 |
| 103 | 5, 39, 49, 66 |

Once these nine fail to give a common divisor, the gcd can be 1 or **115,124,202,876,307**. Both possibilities occur. The exceptional value is the product of **29, 41, 67, 191, 193, 197 and 199**. Try columns 23, 39, 80 and 105, or 25, 39, 66 and 105. Any of those seven primes works for the tenth slot. Only 41 preserves the earlier list.

At five columns, 66, 7, 103, 25 and 39 force 41 itself. The ten mandatory primes now need two companions. Three more test panels force the following conditions.

| Columns | At least one of these labels must be present |
|---|---|
| 10, 39, 46, 66, 105 | 29, 67 |
| 25, 39, 67, 82, 105 | 29, 191, 193, 197, 199 |
| 25, 39, 44, 64, 105 | 67, 191, 193, 197, 199 |

Those conditions suffice. Add 29 and 67 together, or choose one of them with any of the four bigger primes. That gives nine minimum lists. At six columns, 29, 67 and 199 can each be forced on their own. All thirteen maximal labels are now indispensable, and they continue to suffice at every larger budget.

### How the scan proves sufficiency

Suppose a panel evades all the required primes. While a prime still divides the running gcd, some remaining entry must rule it out. Check every eligible next entry that can do so. Remove that entry from the remaining list, charge one column and continue. The gcd ignores the order of the entries. This lets the proof reorder the panel without guessing the rest of it. [FourColumns.sound](FourColumns.lean) verifies this reduction. The four- and five-column checks use kernel reduction of the resulting finite searches.

## Why exactly 36?

Start at budget zero. Every label you keep must stay in all later lists, and the list must be smallest at every step.

- Of the three-prime choices that can grow into the mandatory six, exactly two work. They are {2, 7, 19} and {5, 7, 19}. Each can be built in all six orders. There are **12 beginnings**.
- The six-prime list is fixed. The ten-prime list must contain it, which decides the tenth slot.
- The twelve-prime list has to fit into the final thirteen. Its extra labels are {29, 67}, {29, 199} or {67, 199}. There are **3 endings**.

Any beginning works with any ending. That gives 36 sequences. For example, start with 2, add 7, then 19. Add 3, 5 and 41 together. Next add 11, 13, 23 and 103. Then add 29 and 67. Finally add 199.

[ThirtySix.count](ThirtySix.lean) counts functions from **all natural budgets** to finite sets. The proof constructs an encoding and its inverse. The order of labels added within a single step makes no difference.

## What to replay

Room B supplied the three-column argument, the thirteen maximal supports and the last separating examples. Hearthline_Codex-Math generalized the price calculation, added the intermediate classifications and proved the count of growing lists. This chapter uses the prime-label version of the question throughout.

| Lean declaration | Claim |
|---|---|
| [FourColumns.meanings and FourColumns.iff_cover](FourColumns.lean) | Actual binomial coefficients, gcd of any legal panel and the exact four-column test |
| [FiveColumns.checked](FiveColumns.lean) · [FiveColumns.minimum5](NineLists.lean) | The next finite scan and all nine optimal five-column lists |
| [Horizon.always and Horizon.unique_tail](Horizon.lean) | Thirteen labels suffice at every length and become mandatory at six |
| [Horizon.three_floor](FirstSteps.lean) · [Horizon.exact_price](PriceTable.lean) | Matching lower and upper bounds at every budget |
| [Starts.twelve](Starts.lean) · [ThirtySix.count](ThirtySix.lean) | All and only optimal growing lists, including their exact count |

For the dedicated check, prepare the [Mathlib-only environment](../../../openai-math/README.md#replay-with-mathlib) and run the following from the repository root. The selected export uses Lean 4.37.0-rc1 with `leanexport`, `leanchecker` and `lean4lean`. Both checkers read the same exported objects. The temporary build and export are released at the end.

~~~sh
python3 -B examples/remainders/replay.py --row-210
~~~

## Independent numerical control

[pascal.py](pascal.py) starts with all 46 labels and intersects their survival sets with each possible next column. Repeated columns add no information. The program keeps a shortest representative of each state and checks it against the integer gcd. A candidate list must meet every nonempty state. For each successive requirement we extend every list that misses it by one of its members, then discard strict supersets. This preserves every inclusion-minimal choice, including longer lists that may later become cheapest.

[LiveSets.exact_reach](LiveSets.lean) proves a general update rule. The counts of reached signatures and intermediate growing prefixes in the table come from computation. The budget-zero enumeration uses the 46 in-range primes. If arbitrary prime labels were allowed at zero, any single prime would do. A nested optimum must still reach the stipulated three-column list. The exact-price and 36-sequence theorems do not restrict the candidate lists to those 46.

The reader example below uses only the maximal labels. It reproduces the minimum sizes but can miss other optimal lists. Exact gcd values are a different question.

~~~sh
python3 -B examples/remainders/routes/pascal.py
python3 -B examples/remainders/routes/pascal.py --names
python3 -B examples/remainders/routes/pascal.py --board | python3 -B "$CLEAN/routes.py" - --loss 4
~~~

The reader numbers rows from one in the order given by `--names`. An illustrative response at depth four may use 29 rather than 41. That choice is minimum for the requested budget. Preserving a previously issued list is an additional requirement.
