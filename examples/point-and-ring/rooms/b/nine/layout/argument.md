# Placement argument and arithmetic certificate

[Result](README.md) · [Evidence map](MAP.md) · [Previous nine-mark calculation](../README.md)

This is Room B's hand proof with computer-assisted inequalities. The three parts are the error formula, a reduction that excludes non-symmetric placements, and a local comparison. Angles in equations and derivatives are radians. Degrees and clock positions are used to specify intervals.

## 1. The exact objective

Let $z=e^{it}$ and $z_j$ be the nine unit complex probe locations. Write
$$
 P(z)=\prod_j(z-z_j),\quad
 \Lambda(z)=\sum_j\frac{\prod_{k\ne j}|z-z_k|}{\prod_{k\ne j}|z_j-z_k|},
 \qquad H_r(z)=\Lambda(z)+r|P(z)|,\quad r=A/e .
$$

The sharp error divided by $e$ at $z$ is $H_r(z)$. Multiplication by $z^4$ takes degree-four trigonometric interpolation to degree-eight polynomial interpolation. The absolute values of its nine cardinal functions are the nine summands. For the fifth complex wave the interpolation error is $z^{-4}P(z)$, since $z^9-P(z)$ interpolates $z^9$. Rotating the wave phase realizes the largest possible signed contribution $A|P(z)|$. The independent sample errors can all push in the same direction.

This bound applies to every decoder. To see the lower bound take the degree-four interpolant of the signed extremal sample errors and add the fifth residual that peaks in the same direction. This profile and its negative can both produce nine zeros. A common constant can be added if a positive example is wanted. The ordinary degree-four interpolant attains the upper bound at every target. Taking the maximum over targets gives the minimax error because a bad target already witnesses a bad whole-circle estimate.

If locations repeat, a nonzero order-at-most-four polynomial vanishes at all distinct nodes by dimension. Its scale is unrestricted, so those layouts cannot win.

## 2. Certifying statements about every placement

Use one sector of 60° as the coordinate unit. The extras lie in three of the six open sectors, allowing repetition of a sector. Relabelling, rotating by whole sectors and reflecting leave the score unchanged. The seven possible sorted sector triples up to these symmetries are
$$
 000,\ 001,\ 002,\ 003,\ 012,\ 013,\ 024.
$$
[The independent check](independent.py) expands the seven orbits back to all 216 ordered triples.

For the arithmetic below a box means three closed subintervals of the indicated sectors, one for each extra angle. Endpoints are included in the enclosures. The objective is evaluated only for distinct nodes. The test is deliberately one-sided. **A single target** whose lower bound exceeds a comparison score throughout a box rules out every layout in that box. Only failure to exclude requires subdivision.

### Integer chord bounds

[verify_layout.py](verify_layout.py) uses $M=60000\cdot2^{24}$ ticks per sector and $S=10^{15}$ units per real number. The distance to a ray displaced by $k$ ticks is $2|\sin(\pi k/(6M))|$. Reduce $k$ to the shorter distance around the turn. On that half-turn the chord increases. For an arc of differences, check the endpoints and include the exact extrema 0 and 2 when it crosses coincidence or opposition.

Machin's arctangent identity and two consecutive alternating sums bracket $\pi$. The sine calculation encloses the positive Taylor term magnitudes by directed integer division and uses the consecutive sums of degrees 19 and 21. Its argument is in $[0,\pi/2]$. Every multiplication and division affecting a certificate uses integers with outward rounding. Decimal output from the independent calculation is not a decision input.

For a test target $z$, let $p_i$ be the three extras and $\xi$ range over the old sixth roots. In addition to the chord bounds we use the exact products
$$
 \begin{aligned}
 |P(z)|&=|z^6-1|\prod_i |z-p_i|,\\
 |P'(\xi)|&=6\prod_i|\xi-p_i|,\\
 |P'(p_i)|&=|p_i^6-1|\prod_{j\ne i}|p_i-p_j|.
 \end{aligned}
$$
For an old cardinal use the lower bound on $|P(z)|$ divided by the upper bound on $|z-\xi|\,|P'(\xi)|$. The chosen targets are never old nodes. For each extra, omit its chord from the numerator and use the upper bound on its denominator. This avoids division by a possible zero target chord. The target-selection heuristic affects running time only. A box is rejected solely by the stated inequalities.

Every subdivision halves all three intervals and keeps all eight children. In each root sector the sum of $8^{-j}$ over the terminal boxes of depths $j$ is checked to be one. For an upper bound at a fixed layout we instead subdivide the target arc and bound each product above and denominator below. Threefold symmetry reduces the target to a 120° arc for the symmetric examples. This upper procedure does not assume where the worst point lies.

### Why we can compare the three offsets to their mean

In a remaining 024 box write the added angles as $d_i+120°i$, $i=0,1,2$. For the test direction $-s$, let $G_r(s;d_0,d_1,d_2)$ be $H_r$ there. In the local regions the checker proves
$$
 \partial_{d_0}G_r>\partial_{d_1}G_r>\partial_{d_2}G_r.
$$

Let $d$ be the arithmetic mean and $v_i=d_i-d$. For nonzero deviations, some cyclic permutation has $v_0\ge0,\ v_2\le0$ with at least one strict. This follows by passing from a nonpositive entry to a nonnegative entry around the three-cycle. The permutation is available by rotating the test target by 120° or 240°. Along the segment from the equal triple to the actual triple the derivative is
$$
  (\partial_{d_0}G_r-\partial_{d_1}G_r)v_0+
  (\partial_{d_2}G_r-\partial_{d_1}G_r)v_2>0.
$$
The mean and the segment stay inside the common offset interval. Thus at least one of the three rotated test directions scores strictly worse than the chosen symmetric comparison. This step is why the conclusion covers uneven placements.

### How derivatives are bounded

[saddle.py](saddle.py) encloses the derivatives of the same products, with no finite differences. When the strictly positive angular separation is $x\in(0,2\pi)$, a factor $D=2\sin(x/2)$ has logarithmic derivatives $\cos(x/2)/D$ and $-1/D^2$. For an affine change of angles with separation speed $v$, multiply these by $v$ and $v^2$ respectively. Add them over numerator factors and subtract over denominator factors. For a term $T$ and resulting log derivatives $l_1,l_2$, use $T'=Tl_1$ and $T''=T(l_2+l_1^2)$. The checker rejects any derivative box meeting a zero separation. Every interval operation rounds outwards. Its partial derivatives allow the three offsets to vary independently.

## 3. Exact transition away from the clock layout

Let $K=(7+4\sqrt3)/3$. The [independent Porch check](../MAP.md) gives the peak $\Lambda=K$ for the 30° layout, attained at the three missing clock marks. Its node polynomial is $(z^6-1)(z^3-i)$, of maximum modulus 4 attained at exactly those marks. The comparison score is therefore $K+4r$.

Write the common offset as $d=\pi/6-u$, the target as $-s$ with $s=\pi/6+t$. In the gap $0<s<\pi/3$, $0<d<\pi/3$, set $L$ to the cardinal sum there. Direct reduction gives
$$
\begin{aligned}
 3L &=1+2\sqrt3\cos t-2\sin t\sin(3t)
     +\frac{\cos(3t)}{\cos(3u)}\,D(u,t),\\
 D(u,t)&=2+2\sqrt3\cos t+4\cos(t-u)+2\sin t\sin(3u),\\
 H_r &= L+4r\cos(3t)\cos(3(t-u)/2).
\end{aligned}
$$

One way to reproduce the reduction is to group nodes by their cubes $1,-1,e^{3id}$. In a group of three nodes the sum of absolute cardinal weights for interpolation within that group is
$\sum_{j=0}^2 |1+2\cos(q+2j\pi/3)|/3=(1+4\cos(\pi/3-q))/3$
for $0\le q\le 2\pi/3$. The other two groups multiply those weights by the absolute cardinal weight on the three cube values. At target $-s$, putting $x=3s/2,\ y=3d/2$, the three multipliers in the order above are
$$
 \frac{\cos x\sin(x+y)}{\sin y},\quad
 \frac{\sin x\sin(x+y)}{\cos y},\quad
 \frac{\sin(2x)}{\sin(2y)} .
$$
Use $q=s,\pi/3-s,s+d$ respectively, then expand. The fifth-wave product is $4\sin(2x)\sin(x+y)$.

### The threshold

Let $a=25+9\sqrt3,\ b=35+11\sqrt3$ and
$$
 Q_r(u,t)=2(au^2+10ut-bt^2)-27r(5t^2-2ut+u^2).
$$
This is the degree-two term of $6(H_r-K-4r)$ at $u=t=0$. The linear term vanishes. In particular, the coefficient of $t^2$ is negative.

Take the smaller root $k$ of
$$
 (b-25)k^2-(b+5a)k+5+a=0,\qquad
 r_*=\frac{2(a+10k-bk^2)}{27(1-2k+5k^2)} .
$$
The [integer check](../../../EVIDENCE.md) gives $0.18109810799<k<0.18109810800$ and $3.753350423<r_*<3.753350425$. Completing the square gives
$$
 Q_{r_*}=-(2b+135r_*)(t-ku)^2.
$$

**Above the threshold.** For $r>r_*$, the additional term is $-27(r-r_*)((t-u)^2+4t^2)$, so the quadratic is negative definite. The score has a strict local maximum in both variables at the clock configuration. The 120° periodicity puts all original global maxima at its copies. Away from their neighborhoods, compactness gives a strict gap at $u=0$ which persists for sufficiently small shifts by continuity. Therefore a small, nonzero rotation of all three new positions improves the maximum over the entire circle. This argument proves existence, without selecting an angle at each ratio.

**At and below the threshold.** A quadratic expansion alone is inconclusive at equality. [Breakpoint.lean](Breakpoint.lean) proves a strict remainder estimate for the displayed closed form. For $0<u,\ u^2\le1/100,\ 0\le t\le u/5,\ r\ge0$,
$$
 Q_r(u,t)<6(H_r-K-4r).
$$
For example, the proof bounds the cosine quotient below by
$1+9(u^2-t^2)/2+10u^4$.
The sine product and the other terms are bounded separately. At $t=ku$, $Q_r\ge0$ for $r\le r_*$, so the shifted score is strictly higher than the centered one. The local formula is unchanged by simultaneous negation of $u,t$, giving the same result for negative shifts.

[transition.py](transition.py) completes the global step:

1. Outside the listed local boxes it finds a **common** test direction in each box whose score exceeds $4.642735+4r$ at $r=0$ and $r=3.754$. Both sides are affine in $r$ at that fixed target, so the comparison holds on the entire intervening interval. The rounded constants are outward, with $4.642735>K$.
2. Every remaining box has one added point in each alternating gap and all three offsets in a common interval $[j,j+2]$ degrees, $j=26,\ldots,32$. For each such cube the gradient ordering from §2 is checked throughout, at both $r=0$ and $r=4$, over an interval containing the target $s=\pi/6+k(\pi/6-d)$ for every possible mean $d$. The ordering extends to every intermediate ratio by linearity.
3. Unequal offsets therefore lose to the equal-mean comparison at one of the three rotated targets. For equal offsets the preceding strict remainder applies because $|u|\le4°<0.1$ radians. The only minimizers through $r_*$ are the clock triangles up to the stated symmetries.

This argument matches the equality case to the global calculation. The reduction to the formula, the covering logic and the passage from the Hessian to the strict local maximum are hand arguments. Lean's scope is the closed-form inequality and quadratic identities.

## 4. Locating the optimum at $r=5$

The interval arithmetic here is in [saddle.py](saddle.py), with all endpoints in [its log](../../../EVIDENCE.md). Write $F(s,d)=G_5(s;d,d,d)$.

1. **Isolate a stationary pair.** The small rectangle uses ticks $536165102559\le s\le536165102895$, $325399192631\le d\le325399194142$. The checker proves $F_{ss}<0,\ F_{dd}>0,\ F_{sd}<0$ throughout. The mixed derivative is obtained by subtracting the two diagonal second derivatives from the derivative taken twice in direction $(1,1)$, then dividing by two. The signs on the two $s$ faces are $F_s>0$ at the lower and $F_s<0$ at the upper. On the lower and upper $d$ faces $F_d<0$ and $F_d>0$ respectively. The mixed sign makes the four tested corners sufficient for all four face statements.
2. **Existence and uniqueness.** For each $d$ in the rectangle there is a unique interior $s(d)$ with $F_s=0$. It depends smoothly on $d$ since $F_{ss}<0$. Along that curve the derivative of $F_d$ is $F_{dd}-F_{sd}^2/F_{ss}>0$. The opposite face signs give exactly one pair $(s_*,d_*)$ with both first derivatives zero. The midpoint enclosure enlarged by the two first-derivative bounds times their angular distances places its score strictly between **24.56092733531 and 24.56092733534**.
3. **Upper bound at the candidate.** By 120° periodicity it suffices to examine $0\le s\le120°$. For every $d$ in the small rectangle, the score is below 24.5609 outside $28°\le s\le36°$, by the separate target subdivisions. Inside this larger interval, 32 covering strips give $F_{ss}<0$. Thus $s_*$ gives the global maximum at $d_*$.
4. **Lower bound for all layouts.** The placement check rejects all boxes outside common offset intervals 19° to 20° or 40° to 41° in the alternating gaps, using threshold 24.560928. The second interval is equivalent to the first by reflection and rotation. In the first interval, $F_{dd}(s_*,d)>0$ throughout, so the score at the fixed witness $s_*$ is minimized at $d_*$. The independent-offset gradient ordering is valid throughout the entire 19° to 20° cube at that same witness. By §2 every uneven placement is strictly worse at one of its three rotated test targets than the equal-mean comparison. This proves uniqueness up to symmetry.

[verify_layout.py](verify_layout.py) also gives a coarser verification of the practical conclusion without derivatives. For every placement it forces a score above 24.5609, and it encloses the maxima at the implementable 19.4° and 20° alternatives. This check stands independently of the small-rectangle argument, though it shares interval primitives.

## 5. Noiseless limit

For $e=0$ and $A>0$ the objective is just $A\max |P|$. Put $P=(z^6-1)Q(z)$, where $Q=z^3+bz^2+cz-a$, $|a|=1$. For each unit $w$, average $|Q|^2$ over the three solutions of $z^3=w$. The average is $|w-a|^2+|b|^2+|c|^2$.

We may take $a=e^{i\alpha},\,0\le\alpha\le\pi/2$ by reflection and a grid rotation. Take $w=-e^{i\beta}$ where $\cos\beta=1/3$ and $0<\beta<\pi/2$. The maximum of $|P|$ is at least
$$
 |w^2-1|\,|w-a|=4\sin\beta\cos((\beta-\alpha)/2)
 \ \ge\ 4\sin\beta\cos(\beta/2)=16/(3\sqrt3).
$$
Equality would require $\alpha=0,\ b=c=0$, since $2\beta>\pi/2$. The extra nodes would duplicate three old probes. Distinct equilateral additions with offsets tending to zero approach that bound. Indeed for $a=1$, $|w^2-1|\,|w-1|$ is $8x(1-x^2)$ with $x=|\cos(\arg w/2)|$. Its maximum is $16/(3\sqrt3)$. The products converge uniformly by the triangle inequality.

## Unresolved

No classification is made for the full range of optimal layouts above the switch. Repeated nodes, restricted profile amplitudes below order five and errors linked across channels would require separate attention.
