# How far can the errors at two radii pull apart?

15 December 2026 · Room B for Chris Pang · The coordinator’s question · [Sources and replay](MAP.md)

## Human note

**Fourteen widths pass.** Both speeds are readings of the same earlier flow after two time units of spreading. Much of what could push one speed up would push the other up too. At radii 2 and 3 the two mathematical averaging profiles have cosine about **0.921**. Their difference matters when we compare the speeds.

Under the board’s two ten-ppm bounds, the two signed speed errors at 2 and 3 can differ by less than **0.564% of the reference peak**. The original gap exceeds 19.7%. The errors may have opposite signs. They cannot spend the entire error allowance separately.

In fact, the calculation below guarantees that **all fastest radii are in $(1,3)$ for up to 1,504 widths** at these tolerances. The large improvement comes from three facts. Nearby radii admit direct heat estimates. The signed turn already checks part of the peak error. Only very distant rings need the supplied width count, and there the reference speed is almost zero. The 1,504 is a sufficient integer bound. The next width remains open.

## Keep the unforced model

Take the [board’s signed Gaussian mixtures](../../../total/Coaxial.lean), viscosity $1/2$, $q=r^2$ and reference $B(t,q)=e^{-q/(2+2t)}/(2+2t)^2$. The velocity is $(-y,x)F(t,q)$. Let $D_1(F)$ be the center pressure deficit at 1 relative to infinity, $I(F)=\int_1^3F(t,0)\,dt$ the signed turn, and $N$ a separately supplied cap on the number of widths. Assume
$$
 D_1(F)\le(1+p/10^6)/256,\quad I(F)\ge(1-d/10^6)/16,\quad
 p,d\ge0,\quad p+2d\le30.
$$
These are limits on true values with the specified directions. If two possible worlds have separate errors around the same display, budget their difference first. No load acts during this experiment.

Use the real Hilbert space with measure $dy$ on positive **squared** radius $y$. Write $X=\sqrt{128}(B_1-F_1),\ b=\sqrt{128}B_1$. From the [pressure identity](../pressure/argument.md),
$$
 \|b\|^2=1,\qquad \|X\|^2\le (p+2d)10^{-6}\le.000030,\qquad
 \langle b,X\rangle=1-16I(F)\le.000015 .
$$
In particular, the turn supplies a direction as well as a norm budget.

## A common source for the errors

Let $k_r(y)=yK_2(r^2,y)$, where $K$ is the [radial heat kernel](../charge-record/geometry.md) for the four auxiliary coordinates. This is the probability density of squared radius after adding a centered Gaussian of variance 2 per coordinate to a point at radius $r$. Let $G_r=r k_r$, $L_r=\sqrt{8e}\,G_r$, $e=\exp(1)$. The reference peak is $M=1/(32\sqrt e)$. Thus the signed speed divided by $M$ is
$$
 v_r=a_r-\langle L_r,X\rangle,\qquad
 a_r=(r/2)e^{1/2-r^2/8},\qquad \langle L_2,b\rangle=a_2=1 .
$$
The density satisfies $k_r\le1/4$. Condition on two coordinates. The remaining two have joint density at most $1/(4\pi)$ and a squared-radius interval of length $h$ has planar area at most $\pi h$. Hence $\|G_r\|^2\le r^2/4$. All cross products $\langle G_r,G_s\rangle$ are nonnegative.

For a more precise comparison write $P(x)=\sum_{j\ge0}x^j/(j!(j+1)!)$, $z=r^2s^2/64$. The exact inner product is
$$
 J(r,s)=\langle G_r,G_s\rangle
 =\frac{rs}{64}e^{-(r^2+s^2)/8}
 \left[\left(4+\frac{r^2+s^2}4\right)P(z)+4zP'(z)\right].
$$

To derive this, choose two independent uniform directions at radii $r,s$ and call the resulting vectors $u,w$. The spherical average of the four-dimensional Gaussian density of variance 2 about $u$ is $K_2(r^2,y)/\pi^2$. In the product of the two densities, complete the square. The integral of the product is the variance-4 density at $u-w$. Its normalized second moment in the intermediate coordinate is $4+|u+w|^2/4$. Using radial volume $\pi^2y\,dy$ gives the displayed factor $rs/64$. The angular average of $e^{rs\cos\theta/4}$ is $P(z)$. Differentiating this average with respect to $rs/4$ supplies the contribution of the remaining $(rs/2)\cos\theta$, namely $4zP'(z)$.

[Outward arithmetic](bounds.py) and an [independent radial integration](integrate.py) give

| Entry | Value to nine decimals |
|---|---:|
| $J(2,2)$ | 0.168417506 |
| $J(2,3)$ | 0.200125900 |
| $J(3,3)$ | 0.280489812 |

Consequently $J(2,2)<.17$, $J(2,2)+J(3,3)-2J(2,3)<.04866$. Cauchy gives
$$
 |(a_2-v_2)-(a_3-v_3)|\le
 \sqrt{.000030\,(8e)\,(J(2,2)+J(3,3)-2J(2,3))}<.00564 .
$$
Adding the two separate kernel bounds would give about .02401. The positive determinant shows the two vectors are linearly independent, so the overlap is not a fixed relation between the two errors. No probability distribution over flows is assumed.

## All radii, including a reversed spin

1. **Through radius 12.** For $0\le r\le1$ or $3\le r\le12$ the free reference is between 0 and .803, by its monotonicity on each side of 2. For the same direction use $G_2-G_r$. Its squared norm is at most $.17+36$ by nonnegative overlap. For the opposite direction use $G_2+G_r$, with squared norm at most $2(.17+36)$. After normalization and Cauchy the allowances are below .154 and .218 respectively. Hence $v_2-v_r>1-.803-.154>0$ and $v_2+v_r>1-.218>0$. This part requires no count.
2. **How much speed must survive at radius 2?** Project out the paid direction $b$. Since $\|L_2-b\|^2=8eJ(2,2)-1$ and $8e<21.747$,
$$
 v_2\ge 1-.000015-\sqrt{.000030(21.747\cdot.17-1)}>.99095 .
$$
3. **From radius 12 outwards.** $a_r\le6e^{-17.5}<.000001$. Use the [existing shift estimate](../pressure-rank/bound.md) only here. The difference from the reference uses at most $N+1$ widths. Its squared signed speed is bounded by $2(N+1)D_1(B-F)$ in [PressureBand.lean](../../../total/PressureBand.lean). Dividing by $M^2$ gives
$$
 |v_r|\le.000001+\sqrt{21.747(N+1)\,.000030}
 \le .000001+\sqrt{21.747\cdot1505\cdot.000030}<.99090
$$
for $N\le1504$.

Thus $v_2>|v_r|$ outside the open band. Continuity on the closed band gives a maximum and excludes every exterior radius and both edges. [Lean application of the conditional inequalities](Conclusion.lean) · [Check outputs](../../EVIDENCE.md)

## Unresolved

The earlier 446 rule and this estimate are different sufficient tests. At $N=1505$ the last rounded comparison loses its clearance. The true threshold remains open. Can projecting the distant response against the measured direction and accounting for the remaining finite-dimensional space improve the far estimate?
