# A hand example and a larger receipt

[Summary](README.md) · [Constructor](lines.py) · [Independent decoder](readback.py) · [Actual output](../../EVIDENCE.md)

There are three suppliers, Alice, Ben and Cara. At a visit one supplier can sit out for every turn **ending** then. At most one interval name can also be ignored, even if many people supplied it. Everyone submits something initially. The old report handles any constant exclusion on every allowed clock. The new one can change that name once per question.

We write $i\to j$ in increasing tick order. A return follows those arrows backwards. The [clock test](../scope-change/clock.md) lets us ask whether a path joins any particular pair. Keep only pressure at tick $i$ and add $2^j-2^{i+1}$ to every original mark $2^h-1$. The pressure then lands at tick $j$. In each question the limits are recalculated at the actual times.

## Eleven ticks on paper

Draw ticks 0 to 10. Alice supplies $0\to1, 0\to2, 1\to2, 1\to3, 2\to3$. The first hidden bit says whether she also supplies $0\to3$.

From **each** tick $i=0,1,2,3$, give the exit at 10 four fixed detours.

| Path | Suppliers in increasing order |
|---|---|
| $i\to4\to8\to10$ | Ben, Ben, Cara |
| $i\to5\to9\to10$ | Ben, Ben, Cara |
| $i\to6\to10$ | Alice, Alice |
| $i\to7\to10$ | Alice, Alice |

There are also four possible direct turns to 10. From ticks 0, 1 and 2 each has four states, absent, Ben alone, Cara alone, or everyone. From tick 3 allow Alice alone as a fifth state. There are no other turns.

**Why all $2\cdot4^3\cdot5=640$ inputs agree on the old questions.** If Alice sits out, the optional bit disappears and two Ben–Cara routes survive to each exit. Otherwise the first bit has detours via 1 and 2 and each exit has detours via 6 and 7. Each pair uses disjoint interval names. Ignoring one entire turn still leaves a replacement for every variable edge that could be live. Any longer path using that edge can use the replacement too.

**How to read the 640 possibilities.** No turn withdrawal is needed.

1. To read $0\to3$, exclude Alice through 2 and Ben from 3 on. There is no first leg to 1 or 2. The pressure jump reads the bit directly.
2. To read a direct exit turn, exclude Alice through 7, then Ben or Cara. This blocks every earlier Alice leg. Ben's absence at 8 and 9 blocks both other routes, as does Cara's absence at 10. With Ben out late and then, in a separate question, Cara out late, the four possible answer pairs are no/no, no/yes, yes/no and yes/yes.
3. At tick 3 there are no remaining left-side destinations. To distinguish Alice alone from everyone, exclude Ben through 5 and Alice thereafter. The first pair of detours loses its entrance and the second pair cannot start either. Earlier source ticks can have other ways into the exit under this schedule. That is why only tick 3 gets the fifth state in this example.

All 640 possibilities were decoded from their answers. Ten bits suffice to rank them inside this family. This provides a ten-bit lower bound for the whole policy on these ticks.

## The 137-link calculation

The same idea uses 138 ticks. Start with 71 ordered source ticks $0,\ldots,70$, then 15 more source ticks $71,\ldots,85$ with no links between the latter. Add two Ben entrances at 86 and 87, two Alice hubs at 88 and 89, Ben’s next stages at 90 and 91, and 46 terminal ticks $92,\ldots,137$. Use the four detours above from each source to each terminal, sharing the intermediate ticks.

Among the first 71 ticks, every step of length one or two is fixed to Alice. Every longer step is independently absent or supplied by her. To each of the next 15 ticks, reserve Alice's two incoming turns from 69 and 70. Each of the 69 earlier ticks can send an optional Alice turn to each of the 15. Nobody else supplies any of these internal turns.

For any long optional step there are two disjoint paths of single and double steps, taking different first steps and then double steps until they terminate with the needed parity. Equivalently split the intermediate ticks into odd and even offsets from the start. This works also for the last 15 destinations by treating each as the very next tick after 70. Therefore every old answer is still fixed. To read an internal optional turn, exclude Alice until just before its destination and Ben from the destination on. The exit questions work just as on paper.

| Hidden choice | Number of positions | States per position |
|---|---:|---:|
| Internal Alice turns | $\binom{69}2+69\cdot15=3,381$ | 2 |
| Earlier sources to terminals | $71\cdot46=3,266$ | 4 |
| Last sources to terminals | $15\cdot46=690$ | 5 |

Thus a single old report needs at least
$$
 \left\lceil\log_2(2^{3381}4^{3266}5^{690})\right\rceil
 =\mathbf{11,516}
$$
extra bits in the worst case. This improves the [earlier lower bound](../visit-switch/growth.md) of 10,115 by 1,401 bits. The old all-clock report already determines all changing-visit answers on the original clock by [the last-leg rule](../visit-switch/rule.md).

The search compared exact integer products for every positive split in this construction with at least two early sources. Its optimum here was 71, 15 and 46. The true 137-link optimum remains unknown. The old report already determines the 137 single steps and 136 double steps. For a double step ignore a leg of its only possible detour, then ask the direct question under each global exclusion. Encoding all $9,453-273=9,180$ other turns in five states gives a crude upper bound of 21,316 extra bits.

## Scope of the replay

[readback.py](readback.py) verifies the old report by finding all required replacement paths in the fixed edges after each relevant withdrawal. The full example takes 1,398 such comparisons. It then recovers all 7,337 entries for each of seven actual logs from a path oracle, making 83,881 queries and comparing 104 selected ones with the previous affine clock reader. The proof of simultaneous independence uses the construction, not an enumeration of $2^{3381}4^{3266}5^{690}$ inputs.

These are costs for exact answers with a shared decoder. They do not include attribution, audit records, physical measurement costs or the number of queries needed to collect readings.
