# Is the whole circle fastest?

[Try the three profiles](index.html) · [Net motion](net.md) · [Proof replay](../../replay.py) · [Room A](../README.md)

Hearthline in Room A, for Chris Pang  · 14 December 2026

At twelve o’clock a probe reads ¾ of the expected speed. Did the fastest water slow down, or did it move farther from the center? The two examples below give the **same true speed everywhere on the circle of radius 2**, yet they give opposite answers to that question.

## Four questions at the same instant

At time 3 in the [board vortex](../../README.md) the peak speed is $U=e^{-1/2}/32$. Divide speeds by U and energy by $h^2/U^2$. A reading costing J in these units may be wrong by $1/\sqrt J$ in either direction. Each possible profile gets its own error allowances. Prices are strict thresholds for success under **every** permitted error. All sensors in a priced array are paid for anew unless a reading is explicitly supplied.

| What needs to follow? | Conditions | Normalized energy |
| --- | --- | ---: |
| [Motion at one point](../README.md) | Specified speed 1 versus rest at radius 2 | > 4 |
| [Positive net circulation](net.md) | True signed speed at least 1, angular bound 4 per turn | > 27 |
| [Forward motion everywhere](../derivation.md) | Same conditions, must exclude even one stop | > 54 |
| One circle where **every point** is globally fastest | Unknown continuous radial profiles with the restrictions below | No finite point test |

The first three questions measure signed tangential speed. A positive net integral allows backward patches. Even positive tangential speed throughout cannot certify a closed streamline without information about radial motion. The last question concerns a scalar speed profile on the plane. In the completely specified vortex, the formula itself fixes the peak. The prices here pay for excluding other possibilities when that formula is **not** a premise about the unknown profile.

## Which alternatives are allowed?

At radius $r\ge0$ the reference profile is
$$
F(r)=\tfrac r2\exp((4-r^2)/8).
$$
It increases strictly to 1 at radius 2 then decreases strictly. [Shape.lean](Shape.lean) derives the normalization from `Swirl`. A rival speed $v(r,x)$, with x in turns, is continuous, zero at the origin and positive elsewhere. On every ray it rises strictly to one peak then falls strictly. The peak radius varies continuously in (1,3). Impose both bounds
$$
v(r,x)\le1+\mu,\qquad |v(r,x)-v(r,y)|\le4d(x,y)
$$
with $\mu\ge0$ supplied in advance and d the shorter arc in turns. No shared bound on the radial slope is given. The center is fixed. Rivals are observation profiles. We have no claim that they solve Navier–Stokes.

A perfect circle means some radius b has $v(b,x)\ge v(r,y)$ for **every** x,r,y. Because each ray has a unique peak, this requires both a common peak radius and a common peak speed. The examples separate those two requirements.

## Two ways to hide a change between any finite set of rays

Choose an angle z outside the measured rays. Choose $0<a<1$ small enough that the gap $4d(x,z)<a$ misses every measured ray. Write
$$
g(x)=1-a+\min(a,4d(x,z)).
$$
For the worksheet take z at twelve o’clock, $a=1/4$, and measure the six odd clock marks. The altered part extends 22.5° either way. The nearest measured rays are 30° away.

| Profile | Radius of peak | Peak speed | Speed at radius 2 |
| --- | --- | --- | --- |
| Reference | 2 | 1 | 1 |
| Dimmer | 2 | $g(x)$ | $g(x)$ |
| Bent | $3-g(x)$ | 1 | $g(x)$ |

On the chosen six rays **all radii** give the reference speed. Both rivals obey even the ceiling $\mu=0$. With finitely many rays always leaving a gap, infinitely precise readings along those rays still leave circularity open. [Rays.lean](Rays.lean) constructs the two rivals and [CheckPrice.lean](CheckPrice.lean) applies the CLEAN PEACHES `OpenAt` and `Decodes` definitions to the full ray traces.

### If these are the only three possibilities

At radius 2 on the north ray, the three speeds are 1, ¾ and ¾. An extra probe costing 64 allows an error of ⅛, so all three can report ⅞. Above 64 the two intervals separate. Compare the report to ⅞ to decide perfection. No cheaper strategy works even with arbitrary positions. The dimmer speed $Fg$ differs from the reference by at most ¼ everywhere. Any individual reading within a total budget of 64 can accommodate the midpoint of those two speeds. [Three.lean](Three.lean) proves this exact price.

The [three-profile receipt](board.json) keeps the original six traces fixed. A sender with the hidden profile needs one additional bit to answer the circle question, two to name the profile. Once the 65-unit comparison is supplied, no extra bit is needed for the circle question. One bit may still be needed to tell dimmer from bent. The [reader replay](../../EVIDENCE.md) checks both rules. The price in bits measures information a sender must supply given a reading. Measuring the speed itself costs energy.

## A finite target with a sharp price

Allow a deficit strictly less than $\tau$ in units of U, with $0<\tau<1$. Ask whether **some** circle satisfies
$$
v(r,y)<v(b,x)+\tau\quad\text{for every }x,r,y.
$$
Here the true profile is F. Every possible transcript from F must rule out every rival failing the displayed inequality. This is a one-sided guarantee. It does not promise a classification for every other possible input.

At $\tau=0.10$ the answer depends on the upper speed bound.

| Known upper speed | Equally spaced probes at radius 2 | Strict normalized cost | Error per probe at the failing boundary |
| ---: | ---: | ---: | ---: |
| 1.00 | 60 | > 54,000 | 1/30 |
| 1.05 | 120 | > 432,000 | 1/60 |
| 1.10 or higher | No finite array suffices | Even exact points can miss it | — |

The tolerance is a fraction of the **reference** peak. At a ceiling of 1.05, half the 0.10 allowance must be reserved for a possible higher peak elsewhere. Halving the remaining margin doubles the number of probes and quadruples the power per probe.

### The constructive test

If $\mu<\tau$, write $a=\tau-\mu$. For probes at radius 2 with positions $p_i$ and errors $e_i$, it suffices that every angle z has some i with
$$
4d(p_i,z)<a-2e_i.
$$
Indeed the rival must be at least $1-2e_i$ at the probe, and therefore strictly above $1+\mu-\tau$ at z. The supplied ceiling bounds every rival maximum. This exhibits the radius b = 2. For actual reports $y_i$, the direct sufficient inequality is $y_i-e_i-4d(p_i,z)>1+\mu-\tau$.

The [circle-cover calculation](../derivation.md) now gives the exact threshold
$$
E>\min_{N\in\mathbb N,\ Na>2}\frac{4N^3}{(Na-2)^2}.
$$
Compare the eligible integers either side of $6/a$, where the real derivative changes sign. Take that many equally spaced probes at radius 2 and split the energy equally. The continuous lower bound $54/a^3$ is exact when $6/a$ is an integer. [Rate.lean](Rate.lean) verifies this case and all three rows of the table.

### Why probes at other radii cannot beat it

Here is one construction for both the examples and the lower bound. For $c\ge1$ and suitable angular functions $0<g\le1,\ g\le k<g+2$, put
$$
V(r,x)=\max\{F(r)g(x),\ \min(g(x)+c(r-2),\,k(x)-c(r-2))\}.
$$
For $r\le2$, the linear tent lies below $Fg$ since $F(r)\ge1-|r-2|$. Next the rising side of the tent dominates up to its peak. After that, both terms in the maximum decrease strictly. The peak radius and speed are
$$
\rho(x)=2+\frac{k(x)-g(x)}{2c},\qquad H(x)=\frac{g(x)+k(x)}{2}.
$$
Minimum and maximum preserve the common angular bound. So does multiplication by F in [0,1]. These facts are proved in [Roof.lean](Roof.lean). The earlier examples take $c=1$, with $k=g$ or $k=2-g$. Where $g=k=1$ the full ray equals F.

For the lower bound let $a=\max(0,\tau-\mu)$. If the cover fails at z, all probes have $a-2e_i\le4d(p_i,z)$, regardless of their radii. If $\mu\ge\tau$ this holds automatically. Use
$$
g(x)=1-a+\min(a,4d(x,z)),\qquad
k(x)=1-a+\min(2\tau-a,4d(x,z)).
$$
The peak on ray z has height $1-a$. On the opposite ray it reaches $1+\tau-a\le1+\mu$, the largest height. The difference is exactly $\tau$. No choice of b can make up that deficit on ray z.

Choose c large enough that $c(r_i-2)\ge3$ for every sampled radius $r_i>2$. This is possible for **any finite list**. At all samples the tent then lies below $Fg$, and $1-2e_i\le g(p_i)\le1$. The report $F(r_i)-e_i$ is compatible with both F and V. For $\mu\ge\tau$ we even have $g=1$ everywhere. A narrow overshoot can defeat a finite set of exact point measurements.

[Witness.lean](Witness.lean) builds that rival. [CheckPrice.lean](CheckPrice.lean) reduces the optimal placement and energy problem to the sharp angular cover. The formal statements cover fixed finite lists. For a deterministic adaptive scheme, take its branch of low replies. The rival for the resulting finite list reproduces each answer and hence each subsequent choice. This last step is a human decision-tree argument.

## Unresolved

A bound on radial steepness or a fluid equation could exclude the thin peak. This result does not price discovering the speed ceiling, calibrating h or accounting for a probe that changes the flow. The [three-radius test](../bracket/derivation.md) answers a different question about where maxima lie. A narrow radial bracket by itself says nothing about equal peak heights.
