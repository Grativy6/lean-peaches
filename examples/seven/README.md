# What the last digit kept

[Proof map and replay](MAP.md) · [The original experiment](../binary-slices/README.md) · [Damage before a question](#when-the-source-loses-an-interval)

**Can you identify a list after someone has replaced every entry by its last digit?**

Take six positive integer weights, total 65. The 64 ways of selecting weights must give 64 different sums, counting 0 for the empty selection. Just two numbers from 0 through 65 are missing. [The classification](../binary-slices/PrimeTicket.lean) leaves three possible lists of sums.

| Design | Six weights | Missing sums | Missing last digits | Missing residues mod 17 |
|---|---|---|---|---|
| A | 2, 3, 4, 8, 16, 32 | 1, 64 | 1, 4 | 1, 13 |
| B | 1, 2, 4, 8, 17, 33 | 16, 49 | 6, 9 | 16, 15 |
| C | 1, 2, 4, 8, 16, 34 | 32, 33 | 2, 3 | 15, 16 |

The three lists have exactly the same prime readings. Each adds to 2,080. A reader who kept the counts modulo 17 can distinguish A. The other two columns of missing residues contain the same pair in opposite orders.

## One mark with three possible values

Start at zero. Add 1 for each reading ending in **1**. Subtract 1 for each ending in **3** or **5**. Keep the remainder modulo 3.

| Design | Ending in 1 | Ending in 3 | Ending in 5 | Result |
|---|---:|---:|---:|---:|
| A | 6 | 7 | 7 | −8 ≡ **1** |
| B | 7 | 7 | 7 | −7 ≡ **2** |
| C | 7 | 6 | 7 | −6 ≡ **0** |

This rule [works for every known length](LastDigit.lean) from three visits on. The labels in the last column can change with length. One three-valued symbol is the smallest possible alphabet when all three candidates remain. It takes two bits in a fixed binary encoding.

To see why, set $m=2^{n-2}$ for $n$ visits. The possible missing pairs are $(1,4m)$, $(m,3m+1)$ and $(2m,2m+1)$. Subtract each pair's contribution from the same full grid. The last digit of $m$ cycles through 2, 4, 8 and 6. A always removes a contribution of +1. B and C remove 0 and −1 in some order.

## Why keeping the pairing matters

Look at A and B. Both omit one odd and one even reading. Both omit one reading of remainder 1 and one of remainder 4 modulo 5. In A the odd gap has remainder 1. In B it has remainder 4. **Counting separately loses the pairing.** Measuring both residues on each reading before counting keeps it.

Even the sums of the first, second, third and **every higher power** modulo 10 coincide for A and B. At each exponent the sums agree modulo 2 and modulo 5, hence modulo 10. The final-digit score distinguishes them.

[The general obstruction](Separate.lean) is stronger. Fix any positive modulus in advance. There are arbitrarily long experiments where A and B agree on their prime report and on *all* power sums at that modulus simultaneously. This includes any finite list of fixed moduli by taking their product. The length can depend on the chosen product.

## Which moduli work?

A histogram counts the number of readings of each remainder, including repeats. For a fixed positive modulus $q$, write $q=2^v u$ with $u$ odd.

- [All lengths](AllModuli.lean). A histogram distinguishes the designs at every known length exactly when $v$ is positive and $u$ is at least 5. Even supplying the prime report can't rescue a failing choice uniformly. **10 is the least such modulus.** When the modulus works, parity singles out the even missing number. Its residue modulo $u$ is one of $4m,m,2m$. Cancel the invertible $m$ and read off 4, 1 or 2.
- [One length](OddPeriod.lean). For odd $u$ at least 5 the histogram alone succeeds exactly when $u$ divides none of $m-1,2m-1,m+1$. Seven works exactly at multiples of three visits. Seventeen fails exactly at visit counts congruent to 1, 2 or 6 modulo 8. Pair 17 with parity in a single histogram modulo 34 and every length works.
- [Multiples of six](ModSeven.lean). The prime report is identical for all three. Seven is the smallest modulus that works even if every smaller competitor keeps its full histogram. The sum of squares alone gives **3, 1, 6** modulo 7 for A, B, C respectively.
- [Odd primes](Counts.lean). At a fixed length the sum of squares modulo an odd prime distinguishes exactly what the histogram does. The omitted pair has known sum. Equality of the two square totals forces $2(a-c)(a-d)=0$ when comparing omitted pairs $(a,b)$ and $(c,d)$ of equal sum. In the field this makes the pairs identical up to order. Modulo 9 the step can fail. At four visits A and B give equal square totals modulo 9 and different counts.

## When the source loses an interval

Suppose a reader can ask whether a number is still on the sorted list. A deleted entry always returns no. No reply is corrupted. Count **stored entries** lost in one consecutive stretch, allowing the empty stretch.

| Six visits | First loss making a pair indistinguishable |
|---|---:|
| Any two designs, scattered deletions allowed | 2 |
| B and C, one stretch | 32 |
| A with B or C, one stretch | 62 |

For B and C, remove everything from 16 through 49 inclusive. There are 34 positions and each list already omits two. Each loses 32. The surviving lists coincide. Conversely, C must lose both 16 and 49 to agree with B. A single stretch must take everything between them. [The exact proof](Silent.lean) gives thresholds $2m$ and $4m-2$.

There are 2,081 possible remnants of each kind at six visits if one permits either any one stretch or up to two scattered losses. Both descriptions take the same pair of endpoints, allowing equal endpoints or no loss. What changes is which interior entries disappear.

With a budget from 1 through 31, ask about **1**.

- **Present.** A is out. If either 16 or 49 survives, the answer is C. Otherwise it is B.
- **Absent.** Ask about 64. If also absent, the answer is A. Otherwise ask about 49 alone. Present gives C, absent gives B. In C a single stretch from 1 through 49 would exceed the budget.

[Three adaptive questions](Questions.lean) or [four questions fixed in advance](Fixed.lean) are optimal throughout this range, and likewise up to $2m-1$ for general $m$, with no other record. The general addresses are $1,4m,m,3m+1$.

**Timing matters.** A score saved from the intact list identifies the design even if the whole list later disappears. Recomputing anything on identical remnants gives identical results. [An earlier prime report](Before.lean) sometimes moves the first collision from $2m$ to $4m-2$. At six visits it buys nothing.
