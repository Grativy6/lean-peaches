# One decision for everything finishing now

[Example](example.md) · [Switch limits](changes.md) · [Local implementation](visits.py) · [General Lean results](Visit.lean)

## Which question is being asked?

Use $n\ge1$ pressure links between $n+1$ ordered marks and $m\ge2$ named sources. Each source supplied a nonempty set of intervals. More than one source can supply a given interval. Write $i\to j$, $0\le i<j\le n$, for the turn covering links $i+1,\ldots,j$. We reverse all physical return inequalities together to write paths in increasing order.

Visit $j$ chooses a single excluded source $s_j$, possibly nobody, for **all** turns ending there. A turn is active when an eligible supplier remains. The cost is the number of changes between consecutive choices, with the first choice free. A query can also ignore a set of at most $k$ interval names outright and keep any pressure mask. Every question starts with the original logs. There is no feedback, sequential data collection, or relation between the decisions in different questions.

The [pressure-cycle argument](../withdrawals/graph.md) gives two tests in the exact signed mixture model of [the example](example.md).

- On the original clock $t_i=2^i-1$, some active unignored turn must fit entirely inside live links.
- With every increasing nonnegative assignment of times allowed, we need all return paths for every permitted deletion. These suffice by replacing return segments inside a pressure cycle. They are necessary because adding $2^j-2^{i+1}$ to all original times and keeping only pressure $i$ tests exactly the return from $j$ to $i$. The limits follow the actual clock.

For one fixed schedule let $C(G)$ be the largest equivalent active list. On the original clock fill each missing interval containing more than $k$ distinct active turns. Otherwise turning on just that interval’s links and ignoring all its active subturns exposes the missing interval. On all clocks fill a missing interval when its endpoints are connected after every allowed deletion. A filled edge can always be replaced after the same losses. Both operations are extensive, monotone and idempotent. In particular, a union of equivalent lists remains equivalent to the corresponding union.

**Why the old corrected-clock report suffices on the original clock.** For each constant exclusion keep the [union of covers](../scope-change/clock.md), a subset of the actually active turns that preserves all returns after each deletion. At visit $j$, use just the saved turns ending at $j$ from the constant view for $s_j$. Suppose an actual turn ending there would give a yes. In that constant view, after the same ignored names, a saved path replaces it. The last leg in increasing index order ends at $j$, lies inside the original span and survives. It alone gives a yes on the original clock. Conversely every retained turn so used is genuine and active at its own visit. A corrected clock may require the entire path. Eligibility at the other visits can break it.

## What to retain for any specified set of schedules

An atom is a source and its turn. Let $\pi_s(A)$ be all outputs from eligible atoms of $A$ under schedule $s$. Retain every possible atom whose outputs, whenever delivered, lie in the saved answers:
$$
 \widehat A=\{a:\ \forall s,\ \pi_s(\{a\})\subseteq C_s(\pi_s A)\}.
$$
This works for any fixed menu of schedules and any output relation from atoms with a closure operator per schedule. Indeed $A\subseteq\widehat A$, and every output of the enlarged input lies in the old closure. Closing recovers exactly the same answers. Conversely the answers determine the enlarged input, which contains every compatible input. To merge two inputs under the same menu, unite their enlarged inputs and apply the same operation again. [Visit.lean](Visit.lean) checks these statements in the general form. Supplied evidence and this possibly enlarged list must be kept distinct.

In the cost model here, omit schedules with nobody excluded from the distinction test. Replace all their zero choices with the same real name, once per name. No replacement increases the cost. With at least two names, the original active output is the union of the replacements. Their closed answers determine its closure.

## How to avoid enumerating schedules

[Implementation](visits.py) includes a direct run enumeration for any budget and two faster specializations. Each reports the largest compatible input.

**Original clock.** Start at $i$ and sweep $j=i+1,\ldots,n$. For each final exclusion and each change budget, minimize the number of active turns contained in $(i,j)$, counting the whole span if active. Stay with the same final choice or spend one change and take the best previous entry. Add the active count ending now with start at least $i$ and cap at $k+1$. Choices outside this span can repeat its end choices. If the direct edge is absent for that final choice and the minimum is at most $k$, no supplier eligible there could have supplied the edge. This is the routine called `fixed`.

**Every clock, unlimited changes.** Fix a start $i$ and ignored set. Mark $i$ forced. A later tick $v$ is forced if, for every final choice there, some surviving leg leads to $v$ from a forced tick. Forced ticks are reached under every schedule. The converse holds **simultaneously** for all ticks. At each unforced tick choose an exclusion blocking every leg from forced predecessors. Induction on path length leaves only forced ticks reachable. Pinning the very last choice simply tests its one row. The minimizing earlier choices still work.

[Visit.lean](Visit.lean) checks this recurrence, the simultaneous minimum and the fixed-last-choice test for an ordered graph. The routine `clocks_full` runs the recurrence in parallel for no loss and each single ignored name. When testing a direct turn, skip the case ignoring that turn itself. The result takes polynomial work without enumerating all words. The code for direct clock queries evaluates the affine family. The [path proof](../scope-change/clock.md) justifies using the same summaries for general increasing clocks.
