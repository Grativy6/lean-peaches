# Counting the answers after a withdrawal

[Example and client](README.md) · [The general list theorem](../../CleanPeaches/Translation/Withdrawals.lean) · [The two layers](../../CleanPeaches/Translation/OneWithdrawal.lean)

## Exactly which alternatives matter?

An alternative is a finite set of requirements. A log $A$ is a finite set of such alternatives, one per set of requirements. A later query keeps requirements $S$ and ignores at most $k$ named alternatives $D$. Its answer is yes when some $I$ in $A$ lies inside $S$ and is absent from $D$.

Retain exactly those $I$ in $A$ which strictly contain at most $k$ other members of $A$. Call the resulting list $C_k(A)$.

**Sufficiency.** If a route survives, choose one of smallest size among survivors. Every recorded route strictly inside it still has all its required links. Each such smaller route must therefore be named in $D$. There are at most $k$ of them, so the chosen route is retained.

**Necessity.** Fix a retained $I$. Keep exactly its links and withdraw the recorded alternatives strictly inside it. This costs at most $k$ withdrawals. There is now a yes at $I$ but no yes on any proper subset of $I$. A second log with the same answers must also have $I$, and every strictly smaller route it has must be among those withdrawals. Thus $I$ is retained by the second log too. Interchanging the logs gives equality of retained lists.

Taking the list twice has no further effect. Every nonempty list that equals its own reduction can occur as a log. The number of such lists is therefore exactly the number of answer patterns. This reasoning concerns finite sets of requirements and needs no assumption about their geometry.

## Counting one withdrawal on a line

For $k=1$, the retained list consists of its inclusion-minimal intervals and a second layer of intervals that strictly contain exactly one minimal interval. Each layer is an antichain, meaning no two different members are nested. Conversely, any two layers with these properties give a valid reduced list.

Write the minimal intervals in increasing order of their left endpoints as $[a_i,b_i]$. Their right endpoints must also increase. Use boundaries $a_0=0$ and $b_{m+1}=n+1$ on a line of $n$ links with $m$ minimal intervals.

A second-layer interval $[x,y]$ covering only the $i$th minimum must have

$$a_{i-1}<x\le a_i,\qquad b_i\le y<b_{i+1}.$$

The corner $(a_i,b_i)$ is excluded. These rectangles are independent. An interval from an earlier rectangle has both endpoints smaller than an interval from a later one.

Let $w=a_i-a_{i-1}$ and $h=b_{i+1}-b_i$. To take $s$ incomparable points in a rectangle, choose $s$ left endpoints and $s$ right endpoints and match them in increasing order. Summing the products of binomial coefficients counts all subsets of size $w$ from two groups of sizes $w$ and $h$, by choosing $w-s$ from the first and $s$ from the second. Only the singleton containing the forbidden corner uses that corner, since its interval lies inside every other one. The number of legal choices is

$$g(w,h)=\sum_{s\ge 0}\binom ws\binom hs-1=\binom{w+h}{w}-1.$$

For each nonempty sequence of minimal intervals, multiply these factors. Sum across sequences. Every distinct answer pattern is counted once.

## An integer algorithm

Let $T(i,j)$ count completions given the previous left endpoint $i$ and the current right endpoint $j$. The next choice is the current left endpoint $a$ and the following right endpoint $y$.

$$T(i,n+1)=1,\qquad
T(i,j)=\sum_{a=i+1}^j\sum_{y=j+1}^{n+1}g(a-i,y-j)T(a,y).$$

The number of nonempty lists is $\sum_{j=1}^n T(0,j)$. The [second count](check_count.py) propagates counts in the other direction. It sums over the possible subset sizes directly.

The [client](codec.py) speeds up construction using $g(w,h)=g(w-1,h)+g(w,h-1)+1$ for positive arguments, with zero on the axes. Expanding the equation above gives three contributions.

1. $T(i+1,j)$, with $T(j,j)=0$.
2. For $j<n$, $T(i,j+1)$ minus the unwanted terms with $a=j+1$. This contribution vanishes for $j=n$.
3. The unweighted sum of $T(a,y)$ over the rectangle. Running suffix sums supply this term.

The correction in the second step takes one sum per table cell. The algorithm uses $O(n^3)$ integer operations and $O(n^2)$ table cells. The number of bits per integer increases with the line length.

### Label order

The starting right endpoint increases from 1 through $n$. At each step, order the blocks by increasing $a$, then increasing $y$. The block size is the factor $g$ times its number of completions. Within a block, the rectangle choice is the major digit and the remaining label is the minor digit. Order rectangle choices by subset size, then colexicographic rank of the left subset, then the right subset. Skip the forbidden singleton. For zero-based indices $x_1<\cdots<x_s$ the colexicographic rank is $\sum_{i=1}^s\binom{x_i}{i}$. Subtracting earlier block sizes in this same order reverses the encoding.

A 137-link line gives 400 bits by both integer calculations. Lean checks the abstract reduction, the two layers and the label-width theorem. The arithmetic recurrence and endpoint ranking above are a paper derivation with executable checks.

## How many missing links must we test?

Suppose the receiver may drop at most $r$ of the $n$ links and ignore at most $k$ named intervals. When does this already distinguish every pair of logs distinguishable under *arbitrary* link loss with the same $k$?

Write $m=\max(n-r,0)$ and $T_j=j(j+1)/2$. [Lean checks](../../CleanPeaches/Translation/IntervalThreshold.lean) that the exact condition is

$$m\le1\quad\text{or}\quad T_m\le k+1\quad\text{or}\quad
(r\ge2\text{ and }T_{m-1}\le k).$$

For a fixed kept set, if more than $k$ intervals remain eligible, some interval survives every permitted withdrawal. With $k$ or fewer, the answers distinguish the entire eligible list. The [general criterion](../../CleanPeaches/Translation/Coverage.lean) follows. For each interval $I$, an allowed kept set containing it must contain at most the larger of $k+1$ and the number of subintervals of $I$, counting $I$ itself. Otherwise two logs differing only in $I$ can hide the difference behind enough other routes.

If $m\ge2$, consider an interval of length $m-1$. Any expansion has at least one additional singleton. If only zero or one link can be removed, the middle interval with endpoints 2 and $m$ forces a contiguous expansion of length $m$. With at least two removable links and a shorter interval, there is always room for a gap. Fill to $m$ links with at least one gap. The [number of contained intervals](../../CleanPeaches/Translation/IntervalGap.lean) is then at most $T_{m-1}+1$. These are the two terms in the criterion.

For four links and one named withdrawal, two missing links already suffice. For 137 links and one named withdrawal, the exact minimum is 135. This compares families of possible questions. A single question can involve fewer missing links.
