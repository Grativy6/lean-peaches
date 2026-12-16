# The first prime that has to go

[When the price stays the same](../prime-space/README.md) · [Proof map](MAP.md) · [The theorem](FirstBreak.lean) · [Three examples](Triangle.lean) · [Row 210](../remainders/routes/PASCAL.md)

Pick a row of Pascal’s triangle. Someone will choose up to $k$ inside entries and ask whether their gcd is one. You can prepare a list of primes in advance. If a listed prime divides every chosen entry, answer **no**. Otherwise answer **yes**. The list has to get every such question right.

How long can you keep adding primes as $k$ grows, always using the fewest possible?

**Every row from 2 to 819 admits a list that grows this way forever. Row 820 is the first where every attempt breaks.** The break comes between three and four entries. You have to drop a prime even if you know all the future questions in advance.

We number the columns of row $n$ from $0$ through $n$ and omit both endpoint ones. Repetitions are allowed. The empty selection has gcd zero, so a prime is still needed when $k=0$. Each distinct prime costs one. The minimum ranges over all prime lists, with no bound on the primes you may propose. We compare lists by inclusion, ignoring their order.

## A prime returns

| Up to this many entries | Minimum | One choice for row 820 |
|---:|---:|---|
| 0 | 1 | 2 |
| 1 | 2 | 2, 41 |
| 2 | 4 | 2, 5, 7, 41 |
| 3 | 6 | 2, 5, 7, 41, 43 and **one of 269, 271, 809, 811** |
| 4 | 9 | 2, 3, 5, 7, 13, 41, 43, 163, 409 |
| 5 | 11 | The nine plus **19 and 271** |
| 6 and up | 12 | The eleven plus **811** |

The four six-prime lists are exhaustive. The nine are unique. They contain none of the possible sixth primes. At five entries, columns 410, 9, 260, 165 and 21 have gcd **271**. That makes 271 compulsory again.

[One extra place at one stage suffices](row820/Repair.lean). Pick the seven primes 2, 5, 7, 41, 43, 163, 409 at three. Now you can take the nine at four. Or start with the six ending in 271 and carry 271 alongside the nine at four. Each route reaches the same eleven at five. In fact 271 is forced if you keep every label and want to meet both the three-entry and five-entry minima.

## Can two examples teach you the sixth prime?

Keep just the five primes **2, 5, 7, 41, 43**. Look for examples where the gcd exceeds one and all five fail to divide it. Every sixth prime that works must divide each of those gcds.

| Example | Columns | Extra divisors among 3, 163, 409 |
|---|---|---|
| A | 15, 260, 410 | 3, 163 |
| B | 15, 260, 328 | 3, 409 |
| C | 20, 82, 344 | 163, 409 |

Take any two rows of this little table. There’s always an extra prime in common. **This happens for every pair of examples**, even beyond the table. Each qualifying example has at least two of those three divisors. Any two such pairs intersect.

Taking all three gcds together gives exactly

$$47\,828\,961\,001=269\cdot271\cdot809\cdot811.$$

[Lean verifies](Triangle.lean) both the obstruction for two and the three examples. All four primes divide every missed gcd at this budget. Their product is the greatest common divisor of all the missed gcds. The examples eliminate every other prime. The separate [upper checks](row820/Upper.lean) establish that each survivor always works.

Allow a fourth column and the picture changes. Columns 41, 36 and 2 have gcd 195. Append 40 to get 3, or append 10 to get 13. Neither result is detected by the five. No prime repairs both.

## What a smaller search can hide

Whenever one prime divides every entry another prime divides, the former can stand in for the latter. Pick one replacement per prime across **all** budgets. This [preserves prices and existence of a nested optimum](Support.lean). On row 820 the final twelve labels suffice as a search pool. Restricting to that pool hides 269 and 809 at three columns, leaving two of four winners.

Here is a way to see the difference by hand. For these four primes write $820=ap+b$. Lucas’s theorem says the columns where $p$ fails to divide the entry have the form $cp+d$ with $0\le c\le a$ and $0\le d\le b$. Reflect the columns above 410.

| Prime | Misses among columns 1 through 410 |
|---:|---|
| 269 | 1–13 and 269–282 |
| 271 | 1–7 and 271–278 |
| 809 | 1–11 |
| 811 | 1–9 |

Fewer misses mean more coverage. Both 271 and 811 can stand in for 269. Column 271 prevents 271 from standing in for 809.

The [exchange theorem](Exchange.lean) gives a way back for any row and any valid reduction. Start from **all** minimum lists in the smaller pool. Reverse one such replacement at a time and keep a list when it still works. This recovers precisely the unrestricted minimum lists. In the forward direction each replacement removes one outside prime. A collision would give a shorter working list and contradict minimality.

## Replay

From the repository root with the [pinned dependencies](../../openai-math/README.md) available, Lean, leanexport and leanchecker on the toolchain, run either command.

~~~sh
python3 -B examples/prime-frontier/replay.py --triangle
python3 -B examples/prime-frontier/replay.py
~~~

The first checks the shorter proof about the three examples and their dependencies. The second includes all earlier rows, the price sequence, repairs and exchange theorem. Add `--both` with a compatible lean4lean installed to replay the same export in both checkers. [Catalogue.lean](Catalogue.lean) supplies guesses for earlier rows. Successful reduction in Lean checks every guess, including the lower bounds.

## Unresolved

Does a single spare place suffice at every stage on every row? Paying for one extra prime at a time and paying for just one extra prime once over the whole sequence are different questions.
