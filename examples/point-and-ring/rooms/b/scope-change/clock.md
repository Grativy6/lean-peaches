# Why a retimed clock needs return paths

[Worked example](README.md) · [Physical criterion](../withdrawals/graph.md) · [Path reduction in Lean](ReturnPaths.lean)

## Contract

Take the unforced plane swirls of viscosity $1/2$ from [the mixture model](../../../total/Coaxial.lean). Put $q=r^2$,
$$
 F(t,q)=\sum_j c_j\frac{\exp(-q/(a_j+2t))}{(a_j+2t)^2},
 \qquad a_j>0,\qquad B=G_2
$$
with $B$ the unit-strength reference. The signed speed is $rF(t,r^2)$. For any assigned actual times, the retained limits are
$$
 P_s(F)\le P_s(B),\quad P_s(F)=\tfrac12\int F(s,q)^2dq,\qquad
 I_{uv}(F)\ge I_{uv}(B),\quad I_{uv}(F)=\int_u^v F(t,0)dt
$$
where the pressure integral is over $q\ge0$, pressure is gauged at infinity, and turns are signed and unwrapped. Each turn has $u<v$.

The [earlier criterion](../withdrawals/graph.md) puts a pressure arrow from $s$ to $1+2s$ and a turn arrow from $v$ back to $u$. The reference is forced exactly when there is a directed cycle using a pressure arrow. The same test decides whether every compatible flow has all fastest radii in $(1,3)$ at time 3. The negative direction uses a hand construction with unrestricted finite numbers of signed components, strengths and initial energies. There are no extra pressure lower limits here.

## A physical example checked directly

Take two nominal short turns over marks $0,1,3$, optionally adding the full one. The first two pressure links cover the two short intervals. If the long turn could help, both shorter ones have all their links and at least one survived any one named deletion. Hence the original answers agree.

Shift the times to $2,3,5$. Activate only pressure at 2 and ignore the turn on 2–3. The other turn supplies a lower bound over 3–5. The longer one, when present, supplies a lower bound over 2–5.

| Quantity | Reference | Width 18, strength 7 |
|---|---:|---:|
| Pressure at 2 | 1/864 | 49/42592 |
| Turn on 3–5 | 1/48 | 1/48 |
| Turn on 2–5 | 1/24 | 3/88 |
| Fastest squared radius at 3 | 4 | 12 |

For one term $P_s=c^2/(4(a+2s)^3)$, $I_{uv}=c(v-u)/((a+2u)(a+2v))$, and the maximum of $r\exp(-r^2/(a+2t))$ occurs at $r^2=(a+2t)/2$. The wider swirl meets both remaining short-log limits. The full turn and pressure close a cycle, so agreement with the full log forces $B$. [ClockShift.lean](ClockShift.lean) checks the old answer equivalence, actual new values, rejection of the band by the wider flow and recovery with the long turn. The short turns together also force recovery if neither is ignored.

## Six special shifts on four links

Number ticks $0,\ldots,n$. A named turn on links $i+1$ through $j$ gives a return from tick $j$ to $i$. Put $s_i=a(2^i-1)+c$ for $a>0,\ c\ge0$. A pressure from tick $i$ lands at tick $j>i$ exactly when
$$
 2^j-2^{i+1}=(1+c)/a-1 .
$$
Zero on the right gives every adjacent pressure edge. A positive right side matches at most one pair. In $2^{i+1}(2^{j-i-1}-1)$ the second factor is odd for $j>i+1$. The exponent of two therefore determines $i$ and then the number determines $j$. An unmatched pressure ends at a vertex with no outgoing arrow. Negative right sides give no match.

A common translation with $a=1$ and $c=2^j-2^{i+1}$ works for **every** requested pair. For four links these positive translations are

| Shift | Pressure jump in tick numbers | Return interval in link numbers |
|---:|---|---|
| 2 | 0 to 2 | 1–2 |
| 4 | 1 to 3 | 2–3 |
| 6 | 0 to 3 | 1–3 |
| 8 | 2 to 4 | 3–4 |
| 12 | 1 to 4 | 2–4 |
| 14 | 0 to 4 | 1–4 |

An isolated pressure query now tests exactly the existence of a surviving turn path between those two ticks. The original clock can test every adjacent pair separately.

For one ignored interval, no positive row can be dropped from this panel of affine clocks. For the chosen interval keep just its first and last single-link turns. Compare with the same list plus the direct full turn. Nominal answers agree because both single-link turns fit whenever the full turn fits. No return path involving the full turn can extend outside it, so all other jump tests agree. At the chosen jump ignore the first single-link turn. The full turn now decides the answer. All six witnesses were checked.

More generally for up to $k$ ignored names, a positive jump is necessary in addition to the nominal clock exactly when its length $\ell$ has $\ell(\ell+1)/2-1>k$ proper nonempty subintervals. Choose $k+1$ such intervals for the same counterexample, deleting all but one at the chosen jump. Otherwise the nominal report already exposes presence of that named turn by ignoring all its proper subintervals while keeping precisely its links. All shorter intervals are then exposed too.

## The exact summary under clock changes

For a pooled turn list $G$ and an allowed set $D$ of ignored names, form the strict reachability relation in $G\setminus D$. Take its covers, the reachable pairs for which no distinct intermediate tick splits the return. Save the **union of these covers** over the allowed $D$.

A cover must be a direct undeleted turn, since any path of length two or more exhibits an intermediate tick. Every surviving return can be rebuilt from surviving covers by splitting at an intermediate tick until no split remains. Each split strictly reduces the index span. Conversely all kept edges were supplied. Therefore the saved list recovers every reachability relation after the relevant deletions. Reachability in turn determines all the covers, proving exact equality of distinctions. [ReturnPaths.lean](ReturnPaths.lean) checks both directions and the addition rule. It writes all turn arrows in reverse index order, which reverses every path consistently.

Equivalently, keep a turn when some permitted deletion of *other* names breaks all indirect paths between its endpoints. New turns can be merged and the same reduction applied again. Under any strictly increasing clock on the same ticks, each return segment in a pressure cycle can be replaced by its saved path. The affine jumps above prove necessity for the whole family. The saved list is thus sufficient even when multiple pressure jumps coexist on a nonaffine clock.

For a restricted set of future clocks, this full summary may contain more than is necessary. [The receiver test](sources.md) gives a way to use the earlier answers first.
