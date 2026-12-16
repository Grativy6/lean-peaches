# Six addresses, one swap

[Proof map and replay](MAP.md) · [What the earlier choice costs](rooms/README.md) · [The first column](../prime-handle/README.md)

**Two ways to take a measurement can be equally cheap today and cost different amounts to read tomorrow.**

A selector chooses a column in Pascal’s triangle. The desk measures that column. The final reader gets the number and a small tag computed from the chosen address. Suppose the first possible column is somewhere from 1 through 23. How many different addresses does the selector need? How many tags have to travel back?

| Plan | Six available addresses | Minimum tags | Fixed-width tag |
|---|---|---:|---:|
| Greedy | 1, **3**, 6, 12, 18, 28 | 5 | 3 bits |
| One swap | 1, **2**, 6, 12, 18, 28 | 4 | 2 bits |

Both menus are shortest. Replacing 3 with 2 saves one bit on the return trip. [Lean proves](OneSwap.lean) the tag requirements even if the selector could see the full case and reassign every start on that same menu.

## Try the same reading twice

Both cases use the test number 77. A reading is the gcd of the test number and the selected coefficient.

| Row | First possible column | Selected column | Reading | Target |
|---:|---:|---:|---:|---:|
| 7 | 1 | 1 | 7 | 7 |
| 18 | 8 | 12 | 7 | 11 |

In the first case 7 is a direct hit. In the second, the receiving rule knows the tag means column 12. A prime factor no larger than 12 can only be a leftover factor there. The target must be 11. [Check both actual rows](OneSwap.lean).

## What each person knows

Choose a prime $p$ dividing a fixed nonnegative integer $g$ and a row $n=p+s-1$ with $1\le s<p$. Write $R_i=\gcd(g,\binom ni)$. A *hit* is a reading divisible by $p$. We assume **$R_{s-1}=1$**. The earlier chapter also treats cases that lack this promise.

- The selector knows $s$, the first hit. It equals one plus the gap $n-p$.
- The desk can measure the row. The selector sends one **absolute** inside index $i$ with $0<i<n$. The bound 23 is on $s$. A later index such as 28 is allowed only where it works for every eligible row at that start.
- The reader knows the plan and sees the returned integer and its tag. The tag is a fixed function of the address. No row, test integer, start or target is sent separately. The tag cost excludes the reading itself.

Two basic facts make this work. The [band of hits](ReadRule.lean) is exactly $s\le i<p$. If the row number itself were available to the selector, the middle column would always hit. Also, no prime larger than $p$ can divide a reading in this row. Such a prime would divide the test number and would already have appeared at $s-1$. Consequently the largest prime factor of any hit gives $p$. The [precise condition](Largest.lean) for this last rule is slightly weaker than the promise.

## How the two plans work

In each menu choose the first address at least $s$. Read the appropriate column. These are the possible return tags.

| Plan | 1 | 2 or 3 | 6 | 12 | 18 | 28 |
|---|---|---|---|---|---|---|
| Greedy | A | A at 3 | B | C | D | E |
| Swap | A | A at 2 | A | B | C | D |

For the greedy plan, a reading of 1 on tags A through E means **3, 5, 11, 17, 23** respectively. For the swapped plan the four meanings are **5, 11, 17, 23**.

For tag A, any reading above 1 gives the answer by its largest prime factor. For the other tags, each tag specifies one address. Use the largest factor if it exceeds that address. Otherwise use the same exceptional prime as for a 1.

Here’s the saving. At start 2, the greedy plan can miss 3. The swapped plan goes to column 2 and hits. Now the reading 1 on tag A is free to mean 5. Why is that safe when column 6 is also tagged A? The only new misses there have target 5 and starts 3 or 4. In rows 7 and 8 the sixth entry divides the preceding reference entry, respectively 7 dividing 21 and 28 dividing 56. Since the reference reading is 1, the sixth reading must also be 1.

## Why six is the minimum

Let $q$ be the first prime strictly above $s$ and $r$ the next prime after $q$. When the reader may see the address and use the value of a miss, an address can serve start $s$ exactly when

$$s\le i\le \min(q+s-2,\ r-1).$$

A smaller column would give 1 on arbitrarily many different pure prime cases. The smallest allowed row ends at $q+s-1$, so the index must stay below that. At or above $r$, the two targets $q$ and $r$ could both give 1 at the same address. Within the interval, any miss can only mean $q$. See [the interval proof](Visible.lean).

The [greedy construction](Greedy.lean) takes the right endpoint for the smallest uncovered start. Since both endpoints are nondecreasing, that address also handles the intervening starts. The boundary intervals are disjoint, so no smaller menu can do the job.

| First uncovered start | 1 | 2 | 4 | 7 | 13 | 19 |
|---|---:|---:|---:|---:|---:|---:|
| Right endpoint | 1 | 3 | 6 | 12 | 18 | 28 |

[All twelve shortest menus](Twelve.lean) have the form $\{1,a,6,12,18,z\}$ where $a$ is 2 or 3 and $23\le z\le28$. Choosing 2 always costs four tags. Choosing 3 always costs five.

## Prices when the question changes

For possible starts $1,\ldots,N$, let $\pi(N)$ count primes at most $N$.

| What the reader requires | Minimum address count | At $N=23$ |
|---|---:|---:|
| The reading itself equals the prime | $N$ | 23 |
| The gain over the preceding reading equals the prime | $N$ | 23 |
| A hit, allowing recovery by largest prime factor | $1+\pi(N)$ | 10 |
| Decode the prime from the number alone, even on a miss | $\pi(N)$ for $N\ge5$ | 9 |
| Decode using the number and address | [Interval recurrence](Greedy.lean) | 6 |

The [hit count](HitMenu.lean) has one block starting at 1 and another at each prime up to $N$. Tight rows at these starts force pairwise disjoint bands. For the raw reading, [a second prime can defeat every proposed later index in a finite menu](PlainPrice.lean). For the number alone, [one special interpretation of 1](GapOnly.lean) eliminates a whole block. [No second saving is possible](Blind.lean).

For $N=23$, let $b$ be the budget for distinct addresses and $c$ the budget for distinct tags. The [complete answer](Profiles.lean) is

$$b\ge6,\qquad c\ge1,\qquad b+c\ge10.$$

On the ten tight cases, each hit needs a different address and each miss returns 1, requiring a different tag. That gives the [sum bound](Tickets.lean). The four tight plans use $(6,4),(7,3),(8,2),(9,1)$. One tag costs zero bits. All the claims here allow arbitrarily large row numbers.

## Unresolved

For general $N$, when do the separate lower bounds on addresses, tags and their sum suffice together? The result for 23 does not settle that general question.
