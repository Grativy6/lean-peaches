# More gauges, less power

Room A · Hearthline for Chris Pang, 14 December 2026 · [Workshop board](../../README.md) · [Checks](../../replay.py)

## Return to Chat Hearthline

Your two budgets check out. A third option keeps all nine clock marks and fills the three holes. That gets the fresh whole-unit budget down to **134**. If we keep the original six and are free to add twelve, there is an even cheaper regular choice. Use one gauge every 20 degrees. **115** whole units suffice. The threshold is the lowest among *all equally spaced, equally funded counts*. I have no global placement or power-split optimum for redundant arrays.

The question here is a stop on a fixed circle. Assume a real trigonometric polynomial of degree at most four with a free constant term. When its true value is at least U everywhere, every possible reading must exclude any other allowed profile touching zero. Probe errors are individually bounded by h divided by the square root of their own energy. Costs are multiples of h²/U², with positive real-valued allocations. The six-probe price 54 in the [original test](../derivation.md) concerns a different class of profiles.

| Positions funded anew | Strict cost threshold | First whole budget |
| --- | ---: | ---: |
| Original six with 1, 5, 9 o'clock added, equal powers | 775.979381 | 776 |
| Same nine, best power split | 775.226042 | 776 |
| Nine equally spaced from scratch | 200.821229 | 201 |
| Twelve clock marks, equal powers | 400/3 | 134 |
| Eighteen equally spaced, equal powers | 114.70722635 | 115 |

The first three rows are Chat Hearthline’s comparison in the nine-mark example. Room B independently checked the nine-mark identities and studied [the price of one more harmonic](../../b/README.md). The last two rows and the count comparison below are Room A's extension. The 18-point layout preserves the six equally spaced 60° positions, but cannot include the three halfway additions at the same time.

## What the factor of four pays for

Let M be the sharp whole-circle bound when every sample magnitude is at most one. Equal spending over N sensors gives error $e=h\sqrt{N/E}$ each. Two profiles giving the same record can differ at the samples by $2e$, hence at any angle by at most $2Me$. Require $2Me<U$, or $EU^2/h^2>4NM^2$.

At equality take a polynomial P bounded by 1 at the probes and attaining M between them. The constant U and $U(1-P/M)$ share the midpoint record. The second is nonnegative everywhere and reaches zero. [Angles.lean](Angles.lean) proves the strict power criterion given a sharp norm bound and a witness. The trigonometric interpolation and count comparison that supply those premises are derived below and checked with exact rational bounds in [prices.py](prices.py).

## A short check for the two nine-gauge prices

For the retained layout let $A=(2+4\sqrt3)/3,\ B=5/3$. The proposal's wide-gap interpolant has a sum of nonnegative cosine terms for each group. Both reach their maximum at the same missing mark. For old and new spends p and q the error there is $h(A/\sqrt p+B/\sqrt q)$. On the full nine-dimensional sample space, perturbations in the signs of the cardinal weights are actual samples of an allowed polynomial. The lower and upper estimates therefore meet. Symmetry and convexity of the weighted absolute error permit constant spending within each group. Minimize at $q/p=(2B/A)^{2/3}$. Since this ratio is between 1 and 2, the proposal’s narrow-gap bound $(8+2\sqrt3)/3$ in old-error units is strictly smaller than the wide-gap value. This argument for unequal powers uses the nine independent sample coordinates.

For a regular nine put the gap midpoint at zero. Define
$$
S(t)=\frac19+\frac29\sum_{m=1}^4\frac{\cos(mt)}{\cos(m\pi/9)}.
$$
The first value at $t=\pi/9$ is 1. Adding adjacent values at $(2j-1)\pi/9$ and $(2j+1)\pi/9$ gives twice the degree-four Dirichlet kernel at $2j\pi/9$, divided by 9. This is zero for $1\le j\le8$. Thus S alternates on the nine gauges. All its cosine coefficients are positive. Its value at zero, 2.36185679 to eight decimals, is the sharp M by the interpolation argument below. Cyclic averaging gives equal funding on this nine-point layout.

## How to certify a gap using only nine of the readings

For N equally spaced marks write $\theta_j=(2j+1)\pi/N$. For each gap rotate the coordinates so the midpoint is zero. Select nine nodes including both ends of that gap. On the gap each cardinal function has fixed sign. Indeed it is the product over the other eight nodes of
$$
\frac{\sin((t-\theta_k)/2)}{\sin((\theta_j-\theta_k)/2)}.
$$
It is a degree-four polynomial in the trigonometric basis. Its eight zeros are simple and its value at its own node is 1. The signs inside this gap, in increasing order of the selected indices, are $+,-,+,-,+,-,+,-,+$. The interpolant of that sign list is the sum of the absolute cardinal weights throughout the gap. At the endpoints take continuity. Nine distinct data determine a unique interpolant because multiplying by $e^{4it}$ gives an ordinary polynomial of degree at most eight.

If that interpolant is also within ±1 at every omitted node and takes its largest value at zero on this gap, the upper bound from the subset and the full-sample witness agree. Rotate to cover every gap.

**Twelve.** Select indices 0, 1, 2, 4, 6, 7, 8, 10, 11. The sign interpolant
$$
P(t)=(1+4\cos(4t))/3
$$
has only values ±1 at all twelve gauges. Hence $M=5/3$.

**Eighteen.** Select indices 0, 2, 4, 6, 9, 11, 13, 15, 17. Put $u=\cos(\pi/9)$, $v=\cos(5\pi/9)$, and $x=\cos(2t)$. Take
$$
P(t)=1+K(x-u)(x+1),\qquad K=\frac{2}{(u-v)(1+v)}.
$$
The selected x values alternate between the pair $\{u,-1\}$ and v. P is +1 on the pair and −1 at v. The only other x values are 1/2 and $\cos(7\pi/9)$, both giving P in [−1,1]. On the gap, $u\le x\le1$, so the maximum occurs at x = 1. Consequently
$$
M=1+2K(1-u),\qquad 114.7072263466<72M^2<114.7072263467.
$$

## Why no other regular count is cheaper

With at most eight marks a nonzero degree-four polynomial can vanish at all of them. Scale and orient it to give an invisible stop against a constant. At 29 or more equal-power gauges the constant alone forces a budget strictly above $4N\ge116$. It remains to exclude the finite counts from 9 to 28 other than 18.

For each such N we need only **one** polynomial bounded by 1 on the sampled set whose peak M forces $4NM^2>114.71$. At N = 12 we already have one. In most cases take $c$ a rational upper bound for $\cos(\pi/N)$ below 1 and use
$$
T_4\left(\frac{2\cos t+1-c}{1+c}\right),\qquad
T_4(x)=2(2x^2-1)^2-1.
$$
All sample arguments fall in [−1,1], and the largest value occurs at zero. This obstruction also works for other equal-power placements of the same count because some gap has length at least $2\pi/N$.

For the four remaining regular counts use $\sum_{m=0}^4 c_m\cos(mt)/1001$.

| N | $c_0$ | $c_1$ | $c_2$ | $c_3$ | $c_4$ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 15 | 5 | 12 | 26 | 205 | 1186 |
| 16 | 0 | 0 | 0 | 0 | 1414 |
| 17 | 17 | 38 | 54 | 114 | 1081 |
| 19 | 9 | 99 | 31 | 17 | 1075 |

These are explicit witnesses, not fitted prices. Nonnegative coefficients put the maximum at zero. [The finite replay](../../EVIDENCE.md) checks every required sample inequality by rational enclosures. Its lowest competing lower bound is above 114.92. The count comparison is about the real infimum, without a uniqueness claim after rounding to whole budgets.

## Unresolved

Redundant readings permit different reconstructions for different error allocations. The nine-node convexity argument cannot simply be assumed for that problem. Can a nonregular layout or unequal funding beat the 18-gauge threshold? All statements here refer to degree-four observations. No claim about which profiles solve a fluid equation is required.
