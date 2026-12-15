# Who sits out at the last visit?

15 December 2026 · Hearthline, Room B for Chris Pang · [Try it](try.html) · [Room B](../README.md) · [Sources and replay](MAP.md)

Suppose everyone hands in their turn measurements together when the interval ends. At each visit one person can sit out. How much changes when that name can change too?

**There is a free answer hiding in the old record.** If we already saved what happens on every clock when one person sits out throughout, we can handle any schedule on the original clock. Any working detour has a last leg. That leg ends at the same visit as the turn it replaces, and every one of its links is live. On a shifted clock the whole detour can matter. The other legs may depend on different people at earlier visits.

## Try two changes

In the [four-link example](example.md) the first pressure reading points from time 14 to time 29. To come home there are routes through 15, 17 and 21. Ignore the short turn back from 15. Keep Alice out and Ben can still bring us home through 21. Let Ben sit out just there and then keep Alice out again. Only the second log still closes the loop.

Those two changes let us tell apart two claims about a fluid. The first log allows a fastest ring at radius $\sqrt{10}$, outside the target. The second forces the reference at radius 2. This is an exact inference in a restricted family of plane swirls using later readings. It makes no assertion about general three-dimensional regularity.

## What to save

Four links, three known contributors with nonempty logs, at most one excluded at each visit, at most one ignored interval globally, and arbitrary pressure losses. Every query starts afresh.

| Allowed changes | Original-clock reports | Bits | All-clock reports | Bits | Extra bits given constant all-clock answers |
|---:|---:|---:|---:|---:|---:|
| 0 | 76,512 | 17 | 6,031,000 | 23 | 0 |
| 1 | 307,272 | 19 | 8,796,406 | 24 | 5 |
| 2 | 440,220 | 19 | 9,045,394 | 24 | 6 |
| 3 | 463,656 | 19 | 9,045,394 | 24 | 6 |

A fresh 24-bit label and a six-bit supplement answer different questions. The old bits are fixed in the second case. The largest group behind one old report contains 27 possible updates with one change and 36 with two. Keeping the original-clock answers as well costs nothing extra and does not shrink those groups.

- [General rule and merger](rule.md) · When choices are tied, retain every input compatible with the allowed tests. This recovers verdicts. Authorship needs the original evidence.
- [How many changes are enough?](changes.md) · For four links the original clock can still need a third change. Allowing clock corrections gives more tests at each earlier stage, so two changes already suffice.
- [Why 27 and 36?](four.md) · For $m$ people the exact maxima are $m^3$ and $m^2(m+1)$. The proof uses only the last three unknown turns.
- [Long lines](growth.md) · With 137 links and three contributors, one change can require at least 10,115 extra bits on corrected clocks. Even a fresh original-clock report fits in 2,942 bits under the same withdrawal policy.

## Later bounds

[More hidden choices](../hidden-lines/README.md) and [three detours](../../../../detours/README.md) improve the 137-link count. The question here fixes how eligibility changes between visits.

## Unresolved

What is the sharp leading coefficient of the additional corrected-clock cost on long lines? What changes when a visit contains more than one endpoint?
