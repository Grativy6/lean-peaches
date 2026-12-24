# How many links do we have to check?

A log records an explanation ($E$) and a penalty ($P$) for each of $n$ cases. The timestamps give a strict total order. The case links disappeared. **How many penalties came before their own explanation?** Call this number $B$.

Each event still has a unique ID. Every bijection between the $E$ and $P$ events is possible. One inspection chooses either event of a pair and reveals the ID of its exact mate in the fixed hidden bijection. An adaptive auditor may use previous answers to choose the next ID.

For each cut $t$, including both ends, put

$$
d(t)=\#P\text{ through }t-\#E\text{ through }t,\qquad
M=\max d,\quad m=\min d,\quad h=M-m,\quad w=n-h.
$$

The **width** of a set of counts is its maximum minus its minimum. A singleton has width zero.

## The result

1. The possible counts are every integer from $M$ through $n+m$.
2. With a budget of $q$ inspections, the smallest achievable worst-case remaining width is $\max(0,w-q)$. A fixed list achieves this bound.
3. A fixed set of IDs determines $B$ for every pairing **if and only if** the unqueried event types form at most one run of each type around the circle. Every minimum such set comes from the following rule.

Draw the log clockwise. Choose a cut where $d=M$ and follow the circle to a cut where $d=m$. Call the intervening events the **arc**. Mark every $P$ inside the arc and every $E$ outside it. There are $w$ marks. **Inspect any $q$ distinct marks for $0\le q\le w$.** Even if two marks turn out to be mates, the guarantee holds.

## Why the counts form one interval

In every prefix the surplus of penalties forces at least that many $P$-first pairs. Thus $B\ge M$. To attain equality, scan left to right, pairing each $P$ with any available earlier $E$. Set aside a $P$ when no such $E$ remains. After each step, the number set aside equals the largest prefix surplus so far. Indeed, the number of free explanations equals the number set aside minus the current surplus, so a new penalty gets set aside exactly when the surplus breaks its record. Pair the set-aside penalties with the leftover explanations, all of which arrived later. This gives $B=M$.

Exchange the letters. The minimum number of $E$-first pairs is $-m$, so $\max B=n+m$. Swapping the assigned explanations of two penalties changes $B$ by at most one. The earlier explanation can only decrease its new penalty's contribution and the later one can only increase its new penalty's contribution. Such swaps connect any two bijections. Hence no intermediate integer is skipped.

## Why the marked IDs suffice

Cut the circle at the chosen maximum. Moving a leading $P$ to the end reduces $B$ by one, and moving a leading $E$ increases it by one. The rotated count is therefore $B'=B-M$ for **every** bijection. This constant shift preserves width. It also handles arcs crossing the original end, since the two ends have the same imbalance.

In this order the running height $\#E-\#P$ starts at zero, stays nonnegative and reaches $h$ at the end of the arc. Write $A$ for the arc and $C$ for the rest. The number of marks is

$$
\#P(A)+\#E(C)=n-(\#E(A)-\#P(A))=n-h.
$$

Each mark supplies one bit.

| Mark | Score one precisely when |
|---|---|
| $P$ in $A$ | Its mate is later in the rotated order. |
| $E$ in $C$ | Its mate is earlier and also in $C$. |

These bits sum to $B'$. A $P$-first pair starting in $A$ is counted by the first row. One starting in $C$ is counted by the second. A pair carrying two marks earns $(1,0)$. If both its endpoints appear on the list, the first answer fixes both bits and the second costs one query but causes no double count. After inspecting $q$ distinct marks, at most $w-q$ unit contributions remain unknown. This proves the upper bound.

## Why adaptivity cannot improve the worst case

In the rotated order, fix a pairing in which every explanation comes first. Greedy pairing succeeds because the height never goes negative. Answer all questions from this single pairing.

After at most $q$ queries, delete the $r\le q$ distinct pairs revealed. Repeated questions or questions about known mates can only reduce $r$. Every bijection of the remaining endpoints gives exactly the same transcript, even for an adaptive auditor.

The remaining height stays nonnegative and never exceeds $h$. At any cut it counts the still-present pairs spanning that cut, a subset of the original spanning pairs. The interval result applied to this shorter log gives width at least

$$
(n-r)-h\ \ge\ w-q.
$$

The deleted pairs contribute a known constant. This proves the lower bound, including for any preselected subset of marks. For $q\ge w$ the full list already gives width zero.

## Which fixed sets work?

If unqueried events include four cyclically alternating letters $E,P,E,P$, pair these four internally and complete the other pairs arbitrarily. Switching the two internal matches changes $B$ by one while preserving every queried link. Rotation changes both counts by the same constant.

Otherwise there is an arc containing all unqueried $E$ events and no unqueried $P$ events. Empty or full arcs cover the one-type cases. The two-row score works for any arc after rotation by its known prefix offset. Every mark for this arc belongs to the query set, so the count is determined.

For an arc from cut $a$ to cut $b$, the number of marks is $n-d(a)+d(b)\ge w$. An exact fixed set of size $w$ must therefore consist of precisely these marks, with $d(a)=M$ and $d(b)=m$. For $n=0$ the empty set suffices.

## Example

In **E P E P E P E P**, the four adjacent matches give $B=0$. Matching the first three penalties to the next explanation and the last penalty to the first explanation gives $B=3$. All four counts are possible. Take the first $E$ alone as the arc. The other three $E$ IDs suffice, and any two of those three leave worst-case width one. Even an adaptive auditor needs three inspections to guarantee the exact count.

## Scope and verification

This model requires one linked event of each type per case. A lesson that applies to many later cases, missing events, simultaneous timestamps or restrictions on eligible partners change the problem. Order alone establishes neither understanding nor justification. A source that already knows the links can simply retain $B$ if that is the only question it needs to answer.

Run **python3 -B check_audit.py** with Python 3.9 or later. For $0\le n\le5$ it enumerates 351 event words and 32,055 full pairings. It tests all 277,353 fixed ID sets and solves 1,965 word-and-budget games by minimizing over query choices and maximizing over possible replies. The adaptive solver enumerates remaining bijections to score a stopping decision. The proof above covers arbitrary finite $n$.
