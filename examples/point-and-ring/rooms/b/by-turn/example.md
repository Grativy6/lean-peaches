# Why three links already suffice

[Interactive comparison](try.html) · [Lean calculation](ShiftSix.lean) · [Clock criterion](../scope-change/clock.md)

## Records

A turn named $i$–$j$ spans all links $i,\ldots,j$. It supplies a lower bound on signed center turn. Use [the original reference-relative experiment](../withdrawals/graph.md) with zero allowances, viscosity ½, and the same finite signed Gaussian family. Pressure readings are upper bounds at the left marks of their links.

| Turn | Supplied by | Return after the shift |
|---|---|---|
| 1–1 | Alice | 7 to 6 |
| 1–2 | Ben and Cara | 9 to 6 |
| 2–3 | Ben and Cara | 13 to 7 |
| 3–3 | Ben and Cara | 13 to 9 |
| 1–3 | Alice in the second log only | 13 to 6 |

There is no 2–2 record. Turn measurements are taken forwards in time. The arrows express the reversed inequalities.

## Why either separate report misses the change

**Any clock with one global exclusion.** If Alice’s long turn is available, her 1–1 is backed before the named interval is ignored. At least one of Ben or Cara remains on each of the other three shorter turns. Two routes replace the long turn. One uses 2–3 and 1–1. The other uses 3–3 and 1–2. They share no interval name. Ignoring any one name leaves a route if 1–3 itself still counts. Thus the two logs give identical reachability relations and identical pressure-cycle answers at every allowed clock.

**Independent exclusions on the original clock.** If 1–3 could be used, all three pressure links are live. Turns 1–2 and 2–3 each have two suppliers. At most one supplier per turn is ineligible and only one interval name can be ignored. At least one of these shorter turns works. This establishes equivalence under every such local assignment. Both logs encode to 4729 in [the original-clock book](turns.py).

These two arguments hold simultaneously for the same pair of logs. Together they show the two retained reports cannot recover the next answer.

## Ask for both changes

Translate each mark by 6. Keep only pressure at 6, ignore turn 1–2 and exclude Alice **only** on 1–1. Neither shorter route remains. The pressure at 6 points to $1+2\cdot6=13$. In the second log the surviving long turn returns from 13 to 6, forcing the full reference history and hence fastest radius 2.

In the first log a concrete compatible solution has one Gaussian of starting width 14 and strength $5/2$. Write the pressure at $s$ as $P_s$ and the signed turn on $[u,v]$ as $I_{uv}$.

| Measurement | Reference | Other solution |
|---|---:|---:|
| $P_6$, upper limit | $1/10976$ | $25/281216$ |
| $I_{7,13}$, lower limit | $3/224$ | $3/224$ |
| $I_{9,13}$, lower limit | $1/140$ | $1/128$ |
| $I_{6,13}$, lower limit only in second log | $1/56$ | $7/416$ |

Use $P_s=C^2/[4(a+2s)^3]$ and $I_{uv}=C(v-u)/[(a+2u)(a+2v)]$. At time 3 the other solution is fastest at squared radius $(14+6)/2=10$. [ShiftSix.lean](ShiftSix.lean) checks the two local logical implications, all eight values, the strict maximum, the band failure and the positive recovery. The [raw checks](../../EVIDENCE.md) compare 229,376 original-clock choices and 896 global choices on the clock panel.

Three links are minimal for this separation. On one or two links a direct turn has at most one indirect replacement path. The receiver with all clocks and a global exclusion can test the direct turn by ignoring a name on that alternate path. Repeating this test for each global exclusion exposes every individual response needed by the local policy.

## Limits

The physical inference is retrospective. The last reading is later than time 3. Neither record is a claim about a real detector. The larger clock family and the nonduplication of the globally ignored interval are essential to the comparison.
