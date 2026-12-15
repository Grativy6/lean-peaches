# For one Gaussian width, keep one fifteenth

[Model and pulse](example.md) · [Intervals](single.py) · [Lean arithmetic](OneWidth.lean) · [Why two widths differ](infinite.md)

Suppose the initial angular field is $c e^{-q/d}/d^2$ for one unknown $d>0$, with real $c$. Use the brake in [the example](example.md). Each displayed cumulative charge may differ from its true value times a common positive gain by at most 0.3% in either direction.

**Accept when $0<Y_2\le15Y_{1/8}$.** The reference always passes. Every passing single-width flow has all fastest radii at time 3 in $(1,3)$. A zero field cannot pass. A negative coefficient reverses the whole flow without changing either work or peak radii, so take the unit positive field for the comparisons.

## The two displays exclude broad widths

Let $J_E,J_L$ be true work on the two successive intervals ending at $1/8,2$. The reference [enclosures](bounds.py) imply $J_E/J_L>.0728$. With worst-case errors its first display divided by its final display is above .06748, which exceeds $1/15$.

For $d\ge9.5$ the squared free field relative to its initial value at each contact is
$$
 R(d,t,q)=(d/(d+2t))^4\exp[4qt/(d(d+2t))].
$$
It is at most one and at least $R(9.5,t,a)$ where $a=1.95^2$. Indeed the time derivative of its logarithm is $-8/u+4q/u^2$ with $u=d+2t$. This expression is negative and increases in both $u$ and $q$ on our rectangle. Integrate from zero.

The common weighted integral of the squared initial field cancels. The loaded field is at least $e^{-.02}$ times the free field and at most the free field. Thus
$$
 \frac{J_E}{J_L}\le e^{.04}
 \frac{\int_0^{1/8}e^{-1/(32t)}\,dt}
 {\int_{1/8}^2 e^{-1/(32t)}R(9.5,t,a)\,dt}<.070 .
$$
The [interval integration](single.py) uses 512 cells per interval and monotone endpoint bounds on the two factors separately. Even maximizing the first display and minimizing the final one leaves the fraction below $1/15$. Acceptance forces $d<9.5$.

## Why this excludes exterior maxima after braking

Let $u=d+6$, $r_0=\sqrt{u/2}$, and $M$ be the free speed there at time 3. The free speed squared relative to $M^2$ is $z e^{1-z}$, $z=2r^2/u$, increasing before 1 and decreasing after 1. The loaded speed is no greater.

For $0<d\le2$ the worst possible ratios outside the band occur at $z=1/3$ on the inner side and $z=9/4$ on the outer. Both speed ratios lie below .81. At $r_0$ at least $e^{-.02}>.98$ remains.

For $2\le d\le9.5$, the outer edge gets close. Its ratio is bounded by $\sqrt{(36/31)e^{1-36/31}}<.9942$. The inner side is still below .81. Use the fact that the brake touches only a thin ring.

In $U_3 f_d=S_3 f_d-\int_0^2 S_{3-t}(\gamma U_t f_d)\,dt$, replace $U_t f_d$ in the loss by $S_t f_d$ to bound the loss from above. For each terminal point $x$, divide the free integrand without $\gamma$ by $S_3 f_d(x)$. Completing the square in the intermediate point gives a four-dimensional Gaussian probability density with variance per coordinate
$$
 s=(3-t)(d+2t)/(d+6)\ge .75 .
$$
The numerator is concave in time, and either endpoint gives the bound. Condition on two coordinates. In the remaining two, the set of possible contact points is a disk or annulus of area at most $\pi(b-a)=.4\pi$. The planar Gaussian density is bounded by $1/(2\pi s)$, whatever its mean. Thus the loss fraction is at most $.02\cdot .4/(2\cdot .75)$. At least .99466 of the speed survives. This beats the exterior bound at the free maximizing radius.

In either case $1<r_0<3$. Continuity on the closed band gives a maximum inside. Every exterior point, including both endpoints, loses to $r_0$.

## Limit

The width promise does real work. The [two-positive-width construction](infinite.md) defeats every fixed positive relative tolerance even when the gauge stays on the whole time. This differs from [pressure and signed turn](../pressure-rank/README.md), which access different features of an unforced flow.
