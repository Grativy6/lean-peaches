# Counting answers after a named contributor leaves

[Human example](README.md) · [Encoder](owners.py) · [Direct verification](audit.py) · [Checks](MAP.md)

## The table for turns

Let $n$ be the number of pressure links, $m\ge2$ the fixed number of possible contributors. The withdrawal is either empty or one name. First take the pressure links as independent of the contributors. Each entry for $[i,j]$ describes the union of contributors over all recorded turns contained in the interval, truncated to empty, one specified name, or many. All turns obey the same reference threshold for their interval.

If a route survives on a possibly disconnected set of active links, it lies in a single run of active links. Testing the run entries therefore suffices. Conversely, with exactly $[i,j]$ active, a no before any withdrawal detects empty, a no only after losing a specific name identifies that name, and all yes answers detect many. This proves exact equivalence between tables and answer patterns, even if every name can have several routes.

## Row recurrence

List the entries for $[1,j],[2,j],\dots,[j,j]$. They can only lose contributors as the left endpoint advances. A row therefore starts with $b$ entries marked many, continues up to position $a$ with a single repeated name, then has empty entries. Allow $0\le b\le a\le j$, including $a=b$ with no name.

From row $j-1$ with cutoffs $(b,a)$, a row $(B,A)$ at $j$ is possible under these rules.

1. $B\ge b,\ A\ge a$. Old subintervals keep all their support.
2. If $B<A$ and $B<a$, the two single-name blocks overlap. Their names agree. If $B<A$ and $B\ge a$, any of the $m$ names works.
3. If each individual turn can be supplied by only one person, exclude $B=A>a$. The new shortest multiple entry $[B,j]$ then has no nonempty proper subinterval and would need two contributors on that same turn.

These conditions suffice. Build the log from short intervals to long ones. The two immediate children $[i+1,j]$ and $[i,j-1]$ account for all smaller intervals, with empty children at length one. If their joint entry already gives the desired value, add nothing. To reach a single name from empty, add that contributor. To reach many from one, add a different contributor. To reach many from empty, both children must be empty, exactly the situation in rule 3. Two independent copies can realize it when allowed. This proves reachability.

Let $T_j(B,A)$ count completions **after** a particular allowed row. Its value is independent of the name by symmetry. Start with $T_n=1$. At each step,
$$
 \begin{aligned}
 T_{j-1}(b,a)={}&\sum_{B\ge b,\ A\ge a}T_j(B,A)
   +(m-1)\sum_{B\ge a,\ A>B}T_j(B,A)\\
   &-\delta\sum_{B>a}T_j(B,B).
 \end{aligned}
$$
Sum only over $0\le B\le A\le j$. Use $\delta=1$ for one contributor per turn and 0 for independent copies. Each allowed row is counted once per possible name. The all-empty log is first and is excluded, so the price for an original yes is $\lceil\log_2(T_0(0,0)-1)\rceil$ bits.

[The code](owners.py) uses rectangular suffix sums and two one-dimensional sums. Counting takes $O(n^3)$ integer operations and $O(n^2)$ working entries. The encoder keeps all layers to rank and unrank complete tables, using the number of completions to skip each earlier choice. With one contributor the answer is the [ordinary Catalan count](../withdrawals/labels.md) minus one. With two and independent copies it is $C_{n+1}^2-1$. Withdrawing the other person exposes each person’s minimal routes separately, and their union answers the no-withdrawal question.

## Checks against the old byte

[Direct enumeration](audit.py) first assigns every uncolored log the byte whose original 176 answers match, using the board’s actual codebook. For each ordered pair of contributor logs, it groups the new answer patterns by that byte. There are $3^{10}-1=59,048$ possibilities for disjoint logs and $4^{10}-1=1,048,575$ when a turn may have both supporters. The second set includes the first.

When the byte is already visible the largest group determines the extra fixed width. When encoding both answer families afresh use the sum of group sizes, respectively 2,694 and 4,358. The two questions are alternatives. Neither price covers removal of a named route and a named contributor in the same query.

## What if pressure support can also be withdrawn?

Each reading may have several independent supporters. Assume every pressure initially has support and at least one turn exists. For a specific set of withdrawn names $W$, let $K_W$ be the set of pressure links with someone left and $R_W(S)$ mean that a supported turn fits in $S$, considering turn support alone. With chosen live mask $S$, the verdict is
$$
 R_W(S\cap K_W).
$$
For a terminal log, this is all that is requested. One can test each interval directly. A complete route is vetoed by losing any sole supporter of a necessary reading. A stretch with several complete routes fails under a single departure exactly for the names in the intersection of those veto sets. If no route is complete to start with, record that separately.

**Exact criterion before further additions.** Two logs give the same verdict under every common addition and every link mask if and only if they have the same $K_W$ and the same $R_W$ on every set. Assume a contributor can remain after $W$, every allowed route is nonempty, single-link routes are allowed and each additional reading can be supplied independently.

- When logs merge, the surviving pressure sets take their union and the two turn predicates combine by OR. This proves sufficiency and allows repeated additions before the loss.
- Add only a turn for link $i$, supported by a remaining contributor, and activate only $i$. The result tests membership in $K_W$.
- Add all pressures and no turns. Now the verdict on each mask is $R_W$ itself.

[Contributors.lean](Contributors.lean) proves this for each withdrawn set, so it applies pointwise to a declared family. For none or one withdrawal and independent copies allowed, the $K_W$ jointly require one of $m+1$ states per initially supported link. These are the $m$ single names and many. The $R_W$ jointly require exactly the table above. Every pressure choice is possible with every turn table, so the exact number of distinguishable histories under future additions is
$$
 (m+1)^n\,[T_0(0,0)-1]\qquad(\delta=0).
$$
For two contributors this costs 18 bits at four links and 747 at 137. Pressure support is part of the problem here. [Independent replay](future.py) enumerates all added logs on one and two links. In the latter case 567 initial states meet 1,024 additions, three losses including none and four live masks.

This criterion assumes arbitrary common additions of evidence on the same fixed chain. A narrower admissible menu may erase distinctions the proof exposes. The counts concern retained answers. They assign no physical cost to obtaining the readings.
