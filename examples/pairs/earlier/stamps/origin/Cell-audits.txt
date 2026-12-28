# What if the archive only answers yes or no?

A full link inspection returns the partner of one event. Suppose the archive instead lets us name a penalty and an explanation and ask **“Do these belong together?”** Each question costs one, regardless of the answer. All $n!$ pairings are initially possible. The goal is still the exact number of penalties that preceded their own explanation.

For each penalty $i$, let $r_i$ be the number of explanations before it. Mark these $n$ numbers on a clock with $n$ positions, treating $0$ and $n$ as the same position. At which position could everyone meet with the smallest total walking distance?

**That minimum distance is the exact worst-case number of yes-or-no questions, even with adaptive questioning.** A fixed list achieves it. For $n>0$ the answer is

$$
C=\min_{0\le c<n}\sum_{i=1}^n\min\bigl(|r_i-c|,\ n-|r_i-c|\bigr).
$$

For $n=0$ no questions are needed. In a perfectly alternating log, the marks occupy every clock position once. Summing the distances from any one position gives $\lfloor n^2/4\rfloor$. For ten pairs, that costs **25 yes-or-no questions**, compared with **nine** full link inspections.

**Even recovering just the parity costs all 25.** The count and its parity have the same worst-case cost on every log.

## A fixed list that works

Choose a minimizing $c$ and start reading the circular log immediately after its $c$th explanation, using the original start for $c=0$. The change in the target count is a known constant. Each leading penalty moved to the end subtracts one, and each leading explanation moved to the end adds one.

Each penalty now has some explanations before it and the rest after it. Test all the explanations on the smaller side against that penalty. A yes puts its partner on that side. All no answers put it on the other side. The smaller side has precisely the clock distance from $r_i$ to $c$ entries, even when one side is empty. Summing gives $C$.

## Why fewer questions cannot guarantee success

Write $A_{ij}=1$ when penalty $i$ comes before explanation $j$, and $0$ otherwise. Keep the columns in chronological order. Row $i$ has $r_i$ zeros followed by $n-r_i$ ones. A pairing picks one cell in each row and column, and its score is the sum of those cells.

Answer **no** whenever at least one surviving pairing avoids the queried cell. Delete that cell. Otherwise answer **yes**, which changes nothing because every surviving pairing already contains it. The surviving pairings are exactly the perfect matchings using undeleted cells. At the end at least one exists, so the answers are consistent with a single fixed pairing. Even a procedure that only promises parity can stop only when all these matchings have scores of equal parity.

Choose a surviving matching $\pi$. Draw an arrow $i\to j$ for each undeleted cell $(i,\pi(j))$. Label it

$$
A_{i,\pi(j)}\oplus A_{i,\pi(i)},
$$

where $\oplus$ means exclusive or, equivalently addition modulo two. Along any simple directed cycle we can exchange the matched columns in cyclic order. The new matching has the same score modulo two. Hence the arrow labels sum to zero modulo two around that cycle, and therefore around every directed closed walk.

Group vertices into strongly connected components, so any two vertices in a group can reach each other. In each group choose a root and give vertex $j$ the bit $v_j$ obtained by adding labels along a path from the root to $j$ modulo two. Any two such paths agree because we can close both with the same return path. Thus an arrow within a group has label $v_i\oplus v_j$.

Assign column $\pi(j)$ the bit $v_j$ and row $i$ the bit $A_{i,\pi(i)}\oplus v_i$. The exclusive or of row and column bits now agrees with every undeleted cell inside each group.

For each group independently, toss a fair coin. On heads, flip all of its row and column bits together. Within groups all agreements persist. For a pair of vertices in different groups the two cells $(i,\pi(j))$ and $(j,\pi(i))$ have **one expected disagreement** in total. At least one of those cells was deleted, since two opposite arrows would put the vertices in the same group. The expected total number of disagreements is therefore at most the number of deleted cells. Some choice of flips attains at most that many.

## Why the clock appears

Fix the resulting column string $v$ in the original chronological order. Every predicted row is either $v$ or its complement. Let $D(t)$ count the positions where $v$ differs from a string of $t$ zeros followed by $n-t$ ones. Row $i$ therefore contributes at least $\min(D(r_i),n-D(r_i))$ disagreements.

As $t$ advances from $0$ to $n$, the value of $D$ moves by one per step. Its final value is $n-D(0)$. Join consecutive values with straight lines. Some point $s$ has height $n/2$. It lies on an integer when $n$ is even and halfway between integers when $n$ is odd.

Extend this walk in both directions by $D(t+n)=n-D(t)$. The height is $n/2$ at every copy of $s$ around the clock. The walk can move at most one unit of height per unit of distance. Write $\delta$ for distance on the clock and $c$ for the position opposite $s$. This is an integer position because $s+n/2$ is integral. For every rank $t$,

$$
\min(D(t),n-D(t))
=\tfrac n2-|D(t)-\tfrac n2|
\ge \tfrac n2-\delta(t,s)
=\delta(t,c).
$$

The last equality holds because $s$ and $c$ are opposite. Summing over the rows, every such prediction has at least $C$ disagreements. The number of disagreements for our chosen prediction is at most the number of deleted cells. Thus at least $C$ cells must have been deleted, requiring at least $C$ questions. The fixed list recovers the full count at the cost required even for parity.

## What survives for an arbitrary binary table?

Drop the time order entirely. Give each potential pair an arbitrary zero or one. To find the parity of the sum on an unknown perfect matching, the exact worst-case number of cell queries is

$$
\min_{u,v}\#\{(i,j)\mid A_{ij}\ne u_i\oplus v_j\}.
$$

The directed-cycle argument above proves the lower bound without using the order of the columns. For the upper bound, choose minimizing row and column bits. Ask about every cell where their exclusive or disagrees with the table. Every matching uses each row and column once, so the predicted parity is the exclusive or of all the row and column bits. Flip that prediction once per yes. The result is exact. The clock argument explains why in the chronological case this same cost buys the full integer.

## Replay

Run `python3 -B check_cells.py` with Python 3.9 or later. For all 351 orders through five pairs, an independent decision tree search checks the adaptive optimum separately for the full count and parity. Through six pairs it checks every minimizing cut against every matching and tests the lower bound for all column strings. This covers 1,275 event orders and 697,335 combinations of order and matching. The argument above covers every finite size.
