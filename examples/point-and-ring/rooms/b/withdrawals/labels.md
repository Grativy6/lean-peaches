# Why four pressure links give 41 answer patterns

[Human example](README.md) · [Graph criterion](graph.md) · [Lean subset proof](Intervals.lean) · [Rust results](../../EVIDENCE.md)

## Declare what is already known

Take $k$ pressure links along times $t_i=2^i-1,\ 0\le i\le k$. Pressure $i$ for $1\le i\le k$ is an upper bound at $t_{i-1}$ equal to the reference reading. It points forwards to $t_i$. Each turn channel $[l,r]$, $1\le l\le r\le k$, records a signed lower bound from time $t_{l-1}$ to time $t_r$ at the reference value. It points backwards. These are one-sided bounds with no extra limitations on the signed mixture. With four links the last time is 15, so locating the peak at time 3 is retrospective.

The receiver already knows the clock, the experiment, that every pressure link was present initially, and that at least one turn was recorded. The original band is therefore guaranteed. The hidden state is the nonempty set of recorded turn channels, with at most one copy per interval. A withdrawal means ignore a named measurement, whether or not present. The answer to preserve is whether the remaining bounds still force the band. The fixed-length costs below are **extra** bits for all permitted later queries.

## A family of intervals

After any pressure withdrawals let $S$ be the set of links still supported. The band is guaranteed exactly when **some recorded turn interval lies wholly in $S$**.

The forward implication of the physical proof is simple. The retained pressure links of that interval make a path back to the start of its turn arrow. Conversely, if a directed cycle exists, take one of its backwards arrows. To return from its end to its start, the path must cross each cut of the interval forwards. The only forwards crossing at each cut is that particular pressure link. Thus all links in the interval survived. If no such path exists, the [graph construction](graph.md) supplies a conflicting flow. Forward links alone cannot cycle.

A longer interval containing a recorded shorter one adds nothing under pressure-only withdrawals. Retain the inclusion-minimal intervals. They suffice, and every one can be recovered from the complete pattern of later yes answers by taking the minimal sets $S$ with a yes. This proves both directions of the minimal representation. In [Intervals.lean](Intervals.lean), `same_answers` gives the equivalence for arbitrary collections of finite sets.

## Count the irredundant lists

Order the minimal intervals by their left endpoints. The left endpoints are strictly increasing and the right endpoints must also be strictly increasing. Conversely any such list with $l_j\le r_j$ works.

Here is a direct encoding by walks. Draw $k+1$ upward and $k+1$ downward unit steps from height zero, ending at zero and never going below it. At every valley, immediately after a down step and before the next up step, record the pair
$$
 [\text{number of down steps so far},\ \text{number of up steps so far}] .
$$
Both coordinates increase from valley to valley. They lie in $\{1,\ldots,k\}$, and the nonnegative height gives the interval condition. Given a list, run up to the first right count, down to the first left count, and repeat for the subsequent counts. Finish by using the remaining upward steps and then all remaining downward steps. This is inverse to the encoding.

Reflect the initial segment through the first step below zero of any invalid walk. This pairs invalid walks with walks having $k+2$ upward steps and $k$ downward steps. Consequently the number of valid walks is
$$
 {2k+2\choose k+1}-{2k+2\choose k+2}
 = C_{k+1}=\frac1{k+2}{2k+2\choose k+1}.
$$
The walk with no valleys represents the empty family. The visible original yes excludes it. **The price for arbitrary pressure withdrawals is $\lceil\log_2(C_{k+1}-1)\rceil$ bits** for $k\ge1$.

The same Catalan integers appear as limiting moments in the [separate Laguerre calculation](../width-gap/limits.md). Here they enumerate walks with valleys. Their numerical agreement gives a cross-check and a teaching example. No identification of the physical observables follows from it.

## Which items can be withdrawn?

For exactly one possible pressure loss or none, the critical links are the intersection of the intervals. This intersection can be a single interval or empty. All possibilities occur for $k\ge2$. Thus $1+k(k+1)/2$ answer patterns suffice and are necessary.

If the receiver may also suppress arbitrary sets of named turn channels, keep all pressures and suppress all turns except any chosen one. The resulting answer tests that channel’s membership. The full original set is now necessary and sufficient. The number of patterns is $2^{k(k+1)/2}-1$.

For instance, compare a log with only $[1,1]$ and one with both $[1,1]$ and $[1,2]$. The shorter interval decides every pressure-only question in both logs. Remove that named turn channel instead. The second log retains a proof, the first loses it.

| Withdrawals the receiver can choose on four links | Answer patterns | Bits |
|---|---:|---:|
| None | 1 | 0 |
| At most one pressure | 11 | 4 |
| At most two pressures | 32 | 5 |
| At most three pressures | 41 | 6 |
| Any subset of pressures | 41 | 6 |
| Arbitrary pressure and turn channels | 1,023 | 10 |

[check.py](check.py) enumerates all nonempty logs and compares reachability with interval containment for every pressure subset. [reader.py](reader.py) gives the generated profiles to the local CLEAN PEACHES Rust reader, checks all 1,023 labels on each question and round-trips the two logs above. The count of 32 for at most two pressures here is a finite check. No general bounded-withdrawal formula is needed for the other rows.
