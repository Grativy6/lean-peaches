# What did we count twice?

[Open experiment 18](index.html) · [Proof map and replay](MAP.md) · [Seven questions](chapter.json) · [Gallery](../index.html)

Two rooms each cross eight rows off a list of seventeen. They tell you their counts. You want to know how many rows both crossed off. How much more information do you need?

**Four bits** if one writer can compare the lists. **Fifteen bits from each room** if each must send a single message without seeing the other list.

Both prices are exact. We assume the receiver knows the universe of eligible rows, both counts and the coding convention. Messages have fixed widths and must give the right answer for every pair of subsets of the given sizes. We count the extra information sent. The work of comparing the lists is a separate cost.

## A pencil test

Take five rows. A crosses off rows 1, 2 and 3. B crosses off three rows too.

| B crosses off | Shared | Removed in all | Joint message |
| --- | ---: | ---: | --- |
| 3, 4, 5 | 1 | 5 | `00` |
| 2, 3, 4 | 2 | 4 | `01` |
| 1, 2, 3 | 3 | 3 | `10` |

The two lists cannot be disjoint. The first shared row is forced. Two bits distinguish the three answers and leave `11` unused.

## When the writer sees both lists

Let $N$ be the number of eligible rows, $r$ and $s$ the two removal counts, and $k$ the overlap. The union has size $r+s-k$, at most $N$. The smaller set bounds $k$ from above. That gives

$$L=\max(0,r+s-N)\le k\le U=\min(r,s).$$

Every integer in this interval occurs. Keep A fixed, take $k$ of its rows and fill B with $s-k$ rows from outside A. The two inequalities are exactly what makes these choices possible.

So there are $M=U-L+1=1+\min(r,s,N-r,N-s)$ possible answers. The existing [PEACHES receipt theorem](../../CleanPeaches/Translation/Receipts.lean) gives the exact fixed width

$$b=\lceil\log_2 M\rceil.$$

A writer sends $k-L$ in $b$ bits. The receiver adds $L$ back. With fewer bits, some distinct answers share a code. If the width has to work for every pair of counts on the same universe, the worst case has $\lfloor N/2\rfloor+1$ answers. Both rooms can attain that maximum by removing half the rows, rounded down.

## When each room writes alone

Each room knows both counts and its own selection. The messages are simultaneous and deterministic. Suppose A can send the same message for two different selections $S$ and $U$ of size $r$. Pick a row $x$ in $S$ alone and a row $y$ in $U$ alone.

For $0<s<N$, B can hold $s-1$ other rows fixed and choose either $x$ or $y$ for its last row. Switching from $x$ to $y$ decreases the overlap with $S$ by one and increases the overlap with $U$ by one. At least one choice distinguishes them. For that choice the receiver gets identical messages in the two cases and needs to give different answers.

So when both counts are interior, A must distinguish all $\binom{N}{r}$ possible sets. B must likewise distinguish all $\binom{N}{s}$. Assigning each set its index among sets of its size attains both bounds, for a total of

$$\left\lceil\log_2\binom{N}{r}\right\rceil + \left\lceil\log_2\binom{N}{s}\right\rceil.$$

If either count is zero or $N$, both rooms can be silent. The answer is already determined.

Try **Shift both lists**. The independent codes record which sets the rooms selected. The joint code retains just enough to recover the overlap. The [browser code](codes.js) uses colexicographic order, ranking a set of zero-based positions $x_1<\dots<x_r$ by $\sum_{i=1}^r\binom{x_i}{i}$. The display illustrates one arrangement at a time. The proof covers scattered selections too.

## Back to the diagram

For the [diagram client](DiagramBits.lean), the eligible rows are the long rows at the a-places. Fix the data and stage. Each long row contains the same positive number $a$ of boxes. Write $B(S)$ for the boxes left after erasure at the places in $S$. A mark elsewhere costs nothing.

$$B(S\cup T)=B(S)+B(T)-B(\varnothing)+a\,k.$$

The [existing single-erasure identity](../../New/UpperBound/Divisibility/JetExponent.lean#L262) recovers the number of eligible rows removed from each reading. For fixed readings, different overlaps give combined counts spaced exactly $a$ boxes apart. The receipt price therefore also answers the combined box-count question.

This client studies arbitrary erasure sets on the retained RH reconstruction. Further restrictions on the sets could reduce the price. The seventeen-row examples are finite illustrations. No size assumption about the RH tower comes from them.

## Unresolved

What changes if a room can ask one question before writing, or a small error is acceptable? Those protocols fall outside the simultaneous exact-message theorem.
