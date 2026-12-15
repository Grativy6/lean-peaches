# The last route home

[Try it](try.html) · [Measurement model](../scope-change/clock.md) · [Exact Lean comparison](ShiftFourteen.lean)

Keep only the first pressure. Change the marked times from $0,1,3,7,15$ to $14,15,17,21,29$. Recompute the limits at the actual times. A pressure measurement at $s$ points to $1+2s$, now 29. A signed turn supplies an inequality in the other direction.

A visit is the time a turn finishes. Whoever sits out then is ineligible for every turn finishing then. The first choice is free. We can also ignore one entire turn name, even if everybody supplied it.

| Links covered | Supplied by | Return inequality | Visit |
|---|---|---|---:|
| 1–1 | Everyone | 15 → 14 | 1 |
| 1–2 | Alice | 17 → 14 | 2 |
| 1–3 | Ben | 21 → 14 | 3 |
| 2–4, 3–4, 4–4 | Everyone | 29 → 15, 17 or 21 | 4 |
| 1–4 | Alice alone in log I, everyone in log II | 29 → 14 | 4 |

If Alice counts at visit 4 the answers agree. If she sits out, the direct return could matter. There is always a route through 15 before the named withdrawal. To destroy **both** other detours we must exclude Alice at 2 and Ben at 3. That takes two changes when Alice is out again at 4. With at most one change there are two paths sharing no turn name, so ignoring one name always leaves a replacement for the direct turn. This works for every pressure mask and every clock.

Now seat Alice out at the first two visits, Ben at the third and Alice at the fourth. Ignore 1–1. All three detours disappear. Only log II has a return.

## Check the water

The model uses finite signed mixtures of concentric Gaussians on the unforced plane with viscosity ½ and zero tolerance. For one component of starting width $a$ and strength $C$,
$$
 P_s=\frac{C^2}{4(a+2s)^3},\qquad
 I_{uv}=\frac{C(v-u)}{(a+2u)(a+2v)}.
$$
The pressure at the center is gauged relative to infinity. Turns are signed and unwrapped. The reference uses $a=2,C=1$.

| Reading | Reference limit | Width $14$, strength $33/20$ |
|---|---:|---:|
| $P_{14}$ upper | $1/108000$ | $121/13171200$ |
| $I_{15,29}$ lower | $7/960$ | $7/960$ |
| $I_{17,29}$ lower | $1/180$ | $11/1920$ |
| $I_{21,29}$ lower | $1/330$ | $11/3360$ |
| $I_{14,29}$ lower, log II only | $1/120$ | $11/1344$ |

Log I allows the wider flow. Its fastest squared radius at time 3 is $(14+6)/2=10$, so the ring sits outside the open band from 1 to 3. The last lower bound fails by exactly $1/6720$. Log II closes a pressure cycle, forcing the reference and its fastest radius 2. This is a retrospective inference using later measurements.

On the original clock even unrestricted visit changes cannot separate these logs. Whenever the direct turn could help, all four links are live. Several shorter, permanently backed turns then fit, and only one may be ignored.

[Lean](ShiftFourteen.lean) checks the local exclusion implication, ten readings, recovery, the strict maximum and the band comparison. The route enumeration above is a hand argument. The control test finds exactly four differing settings of 1,024 in the displayed subset of queries. The first excluded name is immaterial in this test.
