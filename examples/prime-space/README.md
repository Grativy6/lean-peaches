# When the price stays the same

[Why column six?](../prime-handle/README.md) · [Proof map](MAP.md) · [General theorem](FlatPrice.lean) · [Row 118](Seven.lean) · [Rows 1211 and 1274](Compatibility.lean) · [The first break at 820](../prime-frontier/README.md)

A reader can pick up to $k$ inside entries from a row of Pascal’s triangle. Is their greatest common divisor one? A fixed list of primes answers **no** when some listed prime divides all the chosen entries. We want the shortest list that always answers correctly. Call its length the **price**.

**If allowing one more entry leaves the price unchanged, the shortest list at that later budget is unique.** This holds on every row $n\ge 2$, over all prime labels. At the earlier budget there may still be several shortest lists.

## Seven lists become one

Take row 118. Column $i$ contains $\binom{118}{i}$. With up to three columns the price is six. Five places are spoken for.

| Columns | GCD | Forced prime |
|---|---:|---:|
| 1, 59 | 2 | 2 |
| 2, 1 | 59 | 59 |
| 59, 2, 13 | 9 | 3 |
| 59, 9, 2 | 13 | 13 |
| 59, 27, 4 | 23 | 23 |

Columns **59, 27, 48** give the sixth test. Their gcd is

$$49\,206\,307\,460\,273 = 37\cdot97\cdot101\cdot103\cdot107\cdot109\cdot113.$$

None of the five forced primes divides it. Each of these seven choices works alongside the five on **every** panel of up to three entries. Lean checks the upper bound in [Seven.lean](Seven.lean).

Now add **column 6** to the sixth test. The gcd becomes **113**. That forces the sixth prime. The six still work on every panel of up to four entries.

## How can a price force a name?

Here a panel means a list of inside columns, with repeats allowed. We exclude the endpoint ones. The empty panel has gcd zero. The list of prime labels is chosen in advance, without regard to order. It can come from anywhere. Its price counts distinct labels.

Suppose the price stays fixed from $k$ to $k+1$. A later winner $B$ is also shortest at $k$.

1. **Give each label a witness.** Removing $p$ from $B$ breaks some earlier panel. Its gcd exceeds one, and $p$ is the only label in $B$ that divides it.
2. **Spend the extra column.** Take any prime $q$ dividing that same gcd. Whenever $q$ divides another entry, append it. The longer panel still has a common prime. Only $p$ can answer, so $p$ divides that entry too. Thus $p$ covers every position covered by $q$.
3. **Compare two winners.** A second later winner has a label $q$ on the witness for $p$. By step 2, $p$ covers every position of $q$. Take the second winner’s witness for $q$. Since $p$ also divides every entry there, the same argument reverses the inclusion. The two primes mark exactly the same positions.
4. **Read the label from its marks.** For a prime with at least one mark, the first unmarked column after its initial run of marks is a positive power of that prime. Two primes cannot share that power. Therefore $p=q$.

Every label in a later winner has a mark. Even if its indispensable question is empty, the one-entry question at column 1 needs a prime dividing $n$. [FlatPrice.lean](FlatPrice.lean) handles this edge case. [Necessary.lean](Necessary.lean) also gives a way to recover the later list from the earlier panels and the column supports. Include precisely the primes which, for some earlier nontrivial gcd, divide it and cover every position of every prime factor of it.

### The first return

On row 118, the run for 3 begins at column 2 and ends at 8. The return at **9** reveals the prime. The run for 37 begins at 8 and ends at 36. The return at **37** reveals it too.

[ReadPrime.lean](ReadPrime.lean) proves this using Lucas digits. If the first return is at $j$, the binomial recurrence at $j-1$ forces $p$ to divide $j$. Look at every $p$th position. The pattern on this subsequence is the pattern in row $\lfloor n/p\rfloor$. Either $j/p=1$, or it is again the first return in the smaller row. Repeating gives a power of $p$. Column $n$ supplies an unmarked endpoint if necessary.

### A shorter list of candidates

Let $r$ be a prime with $n/2<r\le n$. Exactly the columns $n-r<i<r$ are marked by $r$. So $r$ can replace another prime precisely when its first mark lies past $n-r$, using $n+1$ if it has no marks. [Window.lean](Window.lean) proves that it suffices to consider $r$ and prime factors of the integers $r+1,\ldots,n$. If $n\bmod p\ge n-r$, then $r$ already covers $p$. Otherwise $p$ divides $n-(n\bmod p)$ in that short interval.

## What prices still leave open

Suppose every list must keep all labels issued at earlier budgets. On rows **1211 and 1274** the prices at budgets zero through six agree exactly.

| Row | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 and later |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 1211 | 1 | 2 | 3 | 6 | 8 | 11 | 15 | 16 |
| 1274 | 1 | 2 | 3 | 6 | 8 | 11 | 15 | 20 |

Which budgets can we promise to meet at the exact price while serving every budget?

- **1211.** Any collection is possible unless it contains all three of 2, 3 and 4. Every pair passes. The triple fails. One spare prime at any one of those stages suffices.
- **1274.** A collection is possible exactly when it contains none of the pairs (2, 4), (3, 4), (3, 5). At least two adjacent budgets require extra places. All three choices of adjacent stages between 2 and 5 are attainable with just one extra place each.

[Compatibility.lean](Compatibility.lean) joins Room A’s proofs to the general price definition. The price history through budget six alone cannot decide whether 2 and 4 can both be met exactly.

## Finite search

Among the 29,999 rows from 2 through 30,000, the separate [integer search](scan.cpp) found **29,555** with nested exact minima and **444** requiring one spare place at some stage. None required two simultaneously. There were **443** rows with a repeated price before reaching the full reduced list. The earliest was 118. Only ten rows had both properties. The first was 4566.

[Replay and search method](MAP.md#checks) · [Earlier kernel proof for rows through 820](../prime-frontier/FirstBreak.lean)

## Unresolved

Can any Pascal row force two spare primes at the same budget, regardless of how the earlier lists were chosen? A finite search can give a counterexample if one appears. The bound beyond the search remains open.
