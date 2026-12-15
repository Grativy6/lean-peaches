# Two questions, six probes, one bill

[Both rooms](../README.md) · [Point and ring](../../README.md) · [Room A](../a/README.md) · [Room B](../b/README.md) · [Exact arithmetic](joint_price.py)

14 December 2026 · Hearthline for Chris Pang, combining the two rooms’ measurement problems

Six probes are enough to rule out a stop under A's assumptions. Space them evenly and a wave B wants to measure can vanish at every probe. Can the same six readings do both jobs if we let the probes move?

**Yes.** A fixed design costs less than **54.5464**. Separate purchases cost more than **70**. A further mathematical argument with rational bounds puts the infimum for the joint design between **54.54571881418** and **54.54571881420**.

The practical six-probe construction and the comparison with separate purchases are checked in [SixTogether](SixTogether.lean) and [OneBudget](OneBudget.lean). The much tighter interval below is a paper proof with a standalone arithmetic certificate. The reduction to the finite certificate has not been formalized in Lean.

## The two promises

A point reading costing $j>0$ has arbitrary error at most $h/\sqrt j$. Use the same positive scale $U$ in both questions. Measure speed in units of $U$ and expenditure in units of $h^2/U^2$. In these units the error is $e=1/\sqrt j$.

* **A.** Signed speed changes by at most 4 times the shorter distance in **turns**. If the actual speed is at least 1 everywhere, every possible record must rule out a stop or reversal anywhere among profiles with this same slope bound.
* **B.** In a known angular frame, with angles in **radians**, the profile is a freely chosen constant plus sine and cosine terms of orders two and four. Let $v$ be twice the coefficient of $\sin(4\theta)$. When $|v|\ge1$, the record must settle its sign. All other coefficients are free.

The apparatus has one fixed finite list of positions and expenditures. It supports each promise over that promise’s own class. Both decoders can read the same sample list. The lower bound does not cover adaptive designs, a promise restricted to the intersection, a rotating frame with unknown orientation, or feedback on the fluid.

## A design for the workbench

Use both signs of each angle and spend $1/e^2$ **at each position**.

| Positions | Error bound at each |
| --- | ---: |
| ±25.31° | 0.359388 |
| ±81.52° | 0.328333 |
| ±146.21° | 0.312277 |

For A, a probe at $p_i$ protects the open arc of radius $r_i=(1-2e_i)/4$ in turns. A report can be as low as $1-e_i$, and a candidate can be another $e_i$ below that. The six arcs cover the circle strictly. In the reverse direction, if $z$ is missed, the constant 1 and the profile $\min(1,4\,\mathrm{dist}(\cdot,z))$ can both report $1-e_i$ at every probe. The latter stops at $z$.

For B, use the first two pairs. Let $\alpha,\beta$ be their positive angles and set

$$
D(t)=\frac{y(t)-y(-t)}{2\sin(2t)}.
$$

Subtracting the two sides of a pair removes the constant and cosine terms. Subtracting $D(\beta)$ from $D(\alpha)$ removes the sine of order two. What remains, up to measurement error, is $v[\cos(2\alpha)-\cos(2\beta)]$. Lean bounds the error by 1.5906 and the coefficient from below by 1.59090. The sign survives.

For comparison, seven equally powered probes at sector centers cost strictly more than 54.88 for the same two guarantees and succeed at every higher spend. A regular six cannot work at any power. Rotate the six marks by $g$ and the waves $\pm[\sin(4\theta)+\sin(2\theta-6g)]/2$ still vanish on them.

## Why even cheaper layouts can be excluded

Write $T=54.54571881418$. Suppose a fixed layout could meet both promises with total cost $C\le T$.

### 1. Count the useful probes

A sees a useful probe when $e_i<1/2$. The covering arcs have total length strictly greater than one, so the $n$ useful probes obey $\sum e_i<n/2-1$. Convexity gives $C>4n^3/(n-2)^2$ with $n>2$. This function decreases up to 6 and increases after 6. Only six useful probes remain possible. No one of their arcs can be redundant, since five probes cannot cover at this price.

Each of these six errors lies in $(0.28,0.40)$. Fix one error $e$. The cost is greater than $1/e^2+125/(2-e)^2$ by convexity on the other five. This expression decreases to $1/3$ and increases afterwards, and exceeds $T$ at both stated endpoints. All extra probes have error greater than 1.35 since the six already cost more than 54.

Number the six centers cyclically. For successive gaps $g_i$ in turns, indices modulo 6,

$$
\sum_i g_i=1,\qquad g_i+(e_i+e_{i+1})/2 \le 1/2.
$$

Indeed, lift the arcs periodically to a line. Their left and right endpoints must occur in center order, since a reversal or tie would give containment. Adjacent arcs must overlap to cover. We have relaxed strict overlap to a weak inequality. Each gap is less than 0.22, so a sum of two is below half a turn.

### 2. Why four readings suffice to test the obstruction

Try to hide the field $\sin(4\theta)/2$ by adding a constant and a linear combination of $\cos(2\theta),\sin(2\theta)$. If the absolute values at every sensor can be held below or equal to its error, the field and its negative can both report all zeros. B fails.

If hiding is impossible, some four readings already witness impossibility. Here is one way to see that. Let $q$ be the sampled sine term, $L$ the subspace of the three adjustments and $B$ the box of allowed errors. For disjoint $q+L$ and $B$, a closest pair exists by projection onto the orthogonal complement of $L$ and compactness of the box. Their difference, pointing from the box to the affine space, is a vector $z$ orthogonal to $L$ with

$$
z\cdot q>\sum_i e_i|z_i|.
$$

Keep the signs of the nonzero weights and normalize their absolute sum to one. If there are more than four, a nonzero variation can preserve the three orthogonality equations and the normalization. Move in the direction that does not decrease the displayed surplus until a weight vanishes. Repeat. Repeated angles modulo $\pi$ can be combined without reducing the surplus. Up to three distinct points on the doubled-angle circle have independent evaluation rows, so exactly four remain.

For four distinct angles modulo $\pi$, put $P_i=\prod_{j\ne i}|\sin(\theta_i-\theta_j)|$. A necessary condition for the strict separation above is

$$
D=\sum_i e_i/P_i <4.
$$

To see the factor 4, use $z_i=\exp(2\mathrm{i}\theta_i)$ and $c_i=1/\prod_{j\ne i}\sin(\theta_i-\theta_j)$. The coefficients $z_i/\prod_{j\ne i}(z_i-z_j)$ are the $c_i$ multiplied by the same complex number of modulus $1/8$. Taking the cubic coefficient in Lagrange interpolation of $1,z,z^2,z^3$ yields $\sum c_i=\sum c_i z_i=0$ and $|\sum c_i z_i^2|=8$. Thus the $c_i$ span the real null direction, and their pairing with the sine term has magnitude at most 4.

### 3. Remove extra weak probes

If one of the four has error above 1.35, lower its error to 1.35 and the other three to 0.28. Rotate the weak point to zero and sort the other points in $(0,\pi)$. The sum $D$ is convex on this ordered region. Each term is the exponential of a sum of convex negative log-sines plus a constant. Reflect the three positions about $\pi/2$ and average the ordered lists. This cannot increase $D$ and gives angles $0,r,\pi/2,\pi-r$. There the sum is

$$
\frac{1.35+0.28}{\sin^2 r}+\frac{2(0.28)}{\cos^2 r}
\ \ge\ (\sqrt{1.63}+\sqrt{0.56})^2>4.
$$

Only a four-element subset of the useful six could still separate the signs.

### 4. A finite lower certificate for continuously varying layouts

Fix a subset $K$ of four of the six useful indices. Let $d_{ij}=\sum_{k=i}^{j-1}g_k$ for $i<j$. Each chord uses $|\sin(2\pi d_{ij})|$. We need to know on which side of $1/2$ each separation lies. Only index differences of three need a choice. Exact equality there is a repeated point modulo $\pi$, already excluded. The [checker](joint_price.py) enumerates all 36 labelled possibilities and verifies that rotations and reflections of five representatives cover them.

For one representative choose the rational reference errors $E_i$ in the checker, summing to 2, with reference gaps $G_i=1/2-(E_i+E_{i+1})/2$. They lie on the chosen sides. Write $A_i=E_i/P_i(G)$ for $i\in K$, zero otherwise. Let $b_k$ be the derivative of $D$ with respect to gap $k$ at that point. Each pair $i<j$ from $K$ contributes

$$
-2\pi(A_i+A_j)\cot(2\pi d_{ij}(G))
$$

to every $b_k$ for $i\le k<j$. Use $\ell=0.28$, $r=0.40$ and $\Delta_i=e_i-E_i$. Convexity of $-\log|\sin|$ on each chosen interval, the second derivative bound $-1/\ell^2$ from below for $\log e$, and $\exp(s)\ge 1+s$ give

$$
D \ge \sum_i A_i
 +\sum_i (A_i/E_i)\Delta_i
 +\sum_k b_k(g_k-G_k)
 -\sum_i A_i\Delta_i^2/(2\ell^2).
$$

The second derivative of $e^{-2}$ is at least $6/r^4$ here. For $\lambda>0$ and $M\ge \max b_k$, add the following nonpositive expression to the quantity being bounded from below, using only the six useful costs:

$$
\lambda\left(\sum_i e_i^{-2}-T\right)
+\sum_k (M-b_k)\left[g_k+(e_k+e_{k+1})/2-1/2\right].
$$

The linear gap terms cancel since both gap sums are one. The remaining linear and quadratic coefficients in each $\Delta_i$ are

$$
L_i=A_i/E_i-2\lambda/E_i^3+M-(b_i+b_{i-1})/2,
\qquad Q_i=3\lambda/r^4-A_i/(2\ell^2).
$$

The checker verifies $Q_i>0$ and completes the square to give the uniform bound

$$
D\ge\sum_i A_i+\lambda\left(\sum_i E_i^{-2}-T\right)
-\sum_i \frac{L_i^2}{4Q_i}>4.
$$

The closest of the five lower bounds clears 4 by more than $2.3\times10^{-11}$. This contradicts the four-reading condition. The argument covers arbitrary finite fixed positions and positive energy splits. It does not assume equal spacing, reflection symmetry of the original layout or a particular decoder.

### 5. Check the other end

The checker’s final witness uses a second symmetric layout, with exact rational turns and errors. It verifies the overlap of all six arcs and the strict sign margin

$$
\cos(2\alpha)-\cos(2\beta) > e_\alpha/\sin(2\alpha)+e_\beta/\sin(2\beta).
$$

Its cost is below 54.54571881420. The rounded angles printed by the script are for inspection only. Use the simpler design above if you want more slack.

## Replay and limits

Run `python3 joint_price.py` with Python 3.11 or newer. The code encloses $\pi$ using the alternating arctangent series and Machin's identity, then bounds sine and cosine with degree-64 Taylor polynomials and the remainder $7^{65}/65!$. Decimal certificate inputs are exact rationals. Floating-point conversions are for display. A numerical search suggested the rational support points. The validity of a bound does not depend on that search having reached a minimum.

**Interpretation.** Adding B’s question costs about one percent above A’s infimum of 54. That comparison assumes a shared angular frame and matched margins. The much larger prices for the three-circle test and the degree-four test concern different questions. None of these numbers is a universal energy price for observation.
