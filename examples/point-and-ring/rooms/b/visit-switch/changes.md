# How many changes recover every distinction?

[Rules and assumptions](rule.md) · [Sharp examples](visits.py) · [Checks](../../EVIDENCE.md)

Let $r_*$ be the least change allowance for which agreement on all allowed answers implies agreement even with unlimited changes. A visit decides one excluded contributor for all turns with that right endpoint. The first choice is free. We have $n\ge1$ links, $N=n(n+1)/2$ turn names, $m\ge2$ nonempty source logs and at most $k\ge0$ globally ignored turns.

| Clocks | Condition | $r_*$ |
|---|---|---:|
| Original | $k=0,\ m>n$ | $\max(0,n-2)$ |
| Original | Otherwise | $\max(0,\min(n-1,N-1-k))$ |
| All | $k\ge n-1$ | 0 |
| All | $k=0<n-1$ | $n-1$ |
| All | $k=n-2>0$ | 1 |
| All | $1\le k\le n-3$ | $n-2$ |

These are worst cases. A given pair of logs can separate earlier. Recovering every distinction means the complete answer table determines all other answers within the same family.

## Original clock

For a distinguishing query, one side has an active turn $e$ absent on the other side, with at most $k$ active proper subturns there. This follows by keeping a winning, unignored turn and shrinking the live links to its span. Preserve the exclusion at its final tick. Ignore the losing side’s active subturns and pad the ignored set to $k$ proper subturns or all of them, whichever is smaller. Only ticks ending unignored subturns need their original choices too. Assign the remaining ticks by repeating choices between prescribed positions. This needs at most $N-1-k$ changes when positive and never more than $n-1$.

If $k=0,m>n$, the span cannot cover the full line. That would require disabling every supplied turn of the losing log, although only $n$ exclusions are available to cover $m$ nonempty lists. One shorter span saves at least one change.

**Attainment.** For positive claimed $r_*$, take $e=(0,n)$, shortening to $(0,n-1)$ only in the exceptional case. Supply the first $r_*$ single links one each by alternating names. Let the next name alone supply $e$ in one log and let everyone supply it in the other. Add $k$ distinct unused proper subturns supplied by everyone. There are enough by the formula. These consume all withdrawals. To see the difference one has to exclude the chosen sequence of names at the singleton visits and finally at $e$, requiring exactly $r_*$ changes. For $k=0,m\le n$ cycle through all $m$ names instead to keep every list nonempty. In the exceptional case supply the last single link outside the span to everyone. It can be switched off by the pressure mask.

## All clocks

A difference means that, after some deletions, an active turn $e$ on one side has no replacement on the other. For example take a path distinguishing the two reachability relations and one leg that the other side cannot replace. The direct turn must be absent on that side before deletion, since the ignored names are shared. Hold the exclusion at its final tick fixed. We can always isolate this interval by the corresponding pressure jump.

On a span of length $\ell$, deleting its $\ell-1$ other possible final legs suffices. Thus $k\ge n-1$ needs no changes. For $k=n-2>0$ only a full span might cost anything. At least one of the $n-1$ two-leg routes is missing a leg **before** deletions, since otherwise $n-2$ withdrawals cannot break them all. If a final leg is missing, delete the others. If a first leg is missing, keep its head choice and delete the other first legs. At most one change is needed.

For any $k\ge1$, a shorter span takes at most $n-2$ changes. For a full span take the cut of ticks reachable after the original deletions. At most $k$ active turns cross from that set to its complement before deletions. If any interior tick lies on the reachable side, its closing choice cannot change a crossing turn. Free that visit and repeat a neighbor. Otherwise only the start lies on the reachable side. Free a visit ending an active first leg and keep that name deleted. If there are no such legs, free any interior visit and use one deletion for its possible first leg. The same cut still blocks every replacement. At least one change has been saved.

### Why the bound is sharp

For $k=0,1$ or $n-2$ when the table gives a positive result, make $n-1$ routes $0\to i\to n$ with permanent second legs. The first $k$ first legs are permanent and the others have alternating sole suppliers. Continue the alternation onto $0\to n$, which is permanent in the second log. To expose it all the alternating legs must disappear, including the direct one in the first log. This takes $n-k-1$ changes, as needed.

For $2\le k\le n-3$, put $h=k+2$ and create these turns.

- Permanent $0\to1$ and $j\to n$ for $2\le j<n$.
- For $2\le j<h$, permanent $0\to j$ and $j\to h$, plus a sole-supplier $1\to j$.
- For $h\le j<n$, a sole-supplier $0\to j$.
- The direct $0\to n$ with one supplier in the first log and everyone in the second.

Alternate the sole suppliers at heads $2,\ldots,n$. There are $k$ permanent paths through $2,\ldots,h-1$. Any surviving optional leg produces one more path sharing no turn name with those $k$, either $0\to j\to n$ or $0\to1\to j\to h\to n$. Sharing ticks is harmless. With all optional legs suppressed, deleting the $k$ permanent first legs leaves only $0\to1$ from the start in the first log. This distinguishes the logs and requires $n-2$ changes.

The audit checks all 195 positive-threshold constructions for two through seven links, two or three named contributors and all relevant $k$. It also tests all input patterns in the small ranges listed in [the log](../../EVIDENCE.md). The general formulas are hand proofs.
