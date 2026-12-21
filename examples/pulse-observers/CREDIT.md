# What is a private bit worth?

[Change the memory and the inspection time](credit.html) · [Back to the source reader](README.md) · [Proof and replay map](MAP.md)

## The leftover battery can identify a skip

The earlier conditional reader releases the source on ordinary runs and **withheld** on every skipped run. Each path can cost exactly 0.625084 pJ. The balance left over is still different in all four cases. Anyone who sees the fee and the exact remainder can add them and recover the original battery.

Write $B$ for the ordinary pre-read credit, $U$ for the energy of one unit and $r=0.99940925$ for retention per gap. Skipping 15 saves $a=4Ur^2$. Skipping 16 saves $b=4Ur$. In femtojoules, $a$ is about 2.386945 and $b$ about 2.388356. The four credits are $B$, $B+a$, $B+b$, $B+a+b$. They are all distinct. This assumes an exact observation of the battery. No level-meter price was used to measure the battery itself.

We may divert some savings privately before the meter receives them. The public observations are now the three-valued answer, the fixed charge and the retained balance after that charge. Among the three skipped cases, a common retained pre-read credit can be at most $B+a$ because the first skip alone has only that much. We can reach this bound in order.

1. If 15 skips, retain its saving and send a private Yes to 16. Otherwise send No.
2. If 16 skips after a No, retain $4r$ of its four freed units. After another gap these contribute exactly $a$ at the meter.
3. If 16 skips after a Yes, divert all four of its freed units. The meter already has the first saving.

If pulse 16 gets no information from pulse 15, its contribution can depend only on its own event. Any two such local contributions add to a rectangle of values whose diagonals have equal sums. If the three skipped totals coincide, so must the ordinary total. The best possible credit on a skipped run is then just $B$.

So **one private bit of context earns exactly $a$ on a skipped run**, before charging for that context. Any positive improvement requires distinguishing the two possible messages. If the bit costs $c$ pJ at the meter on such a run, the strict improvement survives exactly when $c<a$.

The guarantee is relative to the specified observations. The raw test path, the hidden diversion or the original balance can still reveal the identity. Observing the existing balance while deciding what to deposit also supplies information. It counts as side information in this result.

## An arbitrary sequence of events

The following ledger is a separate mathematical model. All amounts are expressed in final-credit units. The clock and horizon are public. A true event at time $i$ can deposit any amount from zero through $w_i$. A false event deposits zero. Deposits are irrevocable, the controller cannot read the accumulated balance, and every Boolean history is allowed.

The final amount may depend on the number of true events. It must not depend on their positions. Let $F(j)$ denote that amount after a history containing $j$ true events, with $F(0)=0$. Define $d_j=F(j)-F(j-1)$ for one-based contribution numbers $1\le j\le n$.

**The terminal promise determines every reachable prefix balance.** Complete the prefix with only false events. Its credit cannot change. A prefix with $j$ true events must therefore already hold exactly $F(j)$.

The $j$-th true event could occur at any time $i\ge j$. This proves the sharp condition

$$0\le d_j\le u_j,\qquad u_j=\min_{i\ge j}w_i.$$

Conversely the controller can deposit $d_j$ on the $j$-th true event. This covers arbitrary nonnegative weights, including weights that fall late in the run.

## The exact cost of private memory

A state is the context available to choose a deposit and the next state. If the controller has seen $i$ events of which $j$ were true, it may still need the row of future increments

$$d_{j+1},d_{j+2},\ldots,d_{j+n-i}.$$

Two equal-time histories can share a state exactly when those rows agree. Asking for nothing but true events exposes any difference. For the converse, after a false event drop the final entry of the row. After a true event deposit its first entry and drop that entry. The row itself suffices. At each time, the number of distinct rows is the exact required number of states. The maximum over time gives the width of a controller with the clock supplied.

### The single flat block

Suppose there are $k$ private states and $1\le k\le n$. One might try every possible controller to maximize credit. **Only $k$ candidate profiles are needed for any set of simultaneous lower demands on the totals.**

Start at the unconstrained maxima $u_1,\ldots,u_n$. Choose a position $p$ from 1 through $k$. Replace the $n-k+1$ entries starting at $p$ by $u_p$. Keep everything else.

Why does this exhaust the possibilities for meeting lower demands? At public time $k$ there are $k+1$ possible counts. Two, say $a<b$, must share a state. Their next $n-k$ increments must agree in pairs. Repeatedly moving backward by $b-a$ shows that each of the $n-k$ increments after count $b$ equals an increment at or before contribution $b$. None can exceed $u_b$, since the suffix minima are nondecreasing. This caps a whole block even when the original deposits varied irregularly.

The reverse construction merges just enough consecutive counts to fit $k$ states. After event $i$, merge counts from $p-1$ through $p-1+\max(0,i+1-k)$ and shift higher state numbers down accordingly. The merged counts require identical next payments while merged. Either next input preserves the state agreement.

A controller can keep the unrestricted optimum exactly when the suffix-minimum sequence already contains a constant block of length at least $n-k+1$.

### Seventeen events

With capacities $1,2,\ldots,n$ write $T_j=j(j+1)/2$. The best amount after $j$ contributions is $T_j-T_{\max(0,j-k)}$. One placement achieves those maxima simultaneously. At the all-true endpoint the sharp maximum is $T_n-T_{n-k}$. Every placement of the block attains that endpoint. When $k<n$, each placement gives a distinct winning profile and every winning profile comes from one of them.

| States | Bits sufficient to label the states | Best total at 17 |
|---:|---:|---:|
| 1 | 0 | 17 |
| 2 | 1 | 33 |
| 4 | 2 | 62 |
| 8 | 3 | 108 |
| 16 | 4 | 152 |
| 17 | 5 | 153 |

With 16 states the block is two entries long. The controller must give the same amount on two adjacent contributions. There are 16 optimal places to lose the single unit. The display lets you choose one.

## What changes if someone looks early?

A proper checkpoint is a public balance after $r<n$ events. Compare any two histories with the same final number of true events. To keep the checkpoint from revealing their positions, the first $r$ increments must all be zero. For each $j<r$, use a prefix with $j$ true events and another with $j+1$. One extra true event after the checkpoint equalizes the final counts. The checkpoint forces $F(j)=F(j+1)$. This condition is sufficient as well. Thus only the **latest** proper checkpoint matters. The terminal check at $n$ imposes nothing extra.

Under this promise replace the first $r$ capacities by zero and use the same single-block theorem. For the rising capacities put $m=n-k+1$. When a block starts among the forced zeros, the smallest possible loss is $T_{\max(r,m)}$. A block beginning later is available only for $r<k$, with loss $T_r+T_{n-k}$. Use the smaller available loss.

For four states and 17 events, the best total is 62 with no early look, 56 after an inspection at 3, and 48 for any latest inspection from 4 through 14. After 16 it is 17. A different disclosure promise, such as hiding even the count among all nonempty histories, can be stricter. For that one-bit public answer any positive proper checkpoint forces the anonymous extra credit to zero.

## Unresolved

These claims assume a public clock, deterministic transitions, write-only accumulated credit and no borrowing or revision. They do not charge the circuit for keeping the private state, protecting the hidden diversion or providing a clock. A physically readable battery, paid memory, or histories with restricted continuations change the interface.
