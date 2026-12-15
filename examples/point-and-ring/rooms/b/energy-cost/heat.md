# Comparing the same ring in three norms

[Result](README.md) · [Lower bound](lower.md) · [Upper example](upper.md)

## Two time slices

Use squared radius $y$. A physical starting term is $c\,e^{-y/a}/a^2$, with $a>0$. At time $t$ its width is $a+2t$. Let $T_t$ be this heat evolution. For angular factor $F_t$, signed speed is $V_F(r)=rF_3(r^2)$.

Write $\langle\ ,\ \rangle_j$ for the real inner product with measure $y^j\,dy$ on the positive half-line. The subscript here denotes the weight. The [workshop’s kinetic energy](../../../total/MixedEnergy.lean) at time zero and [pressure deficit](../../../total/PressureNorm.lean) at time 1 are
$$
 E(F)=\frac\pi2\|F_0\|_1^2,\qquad P(F)=\tfrac12\|F_1\|_0^2.
$$
They use different weights and different times.

The angular heat equation is radial heat flow in four auxiliary dimensions with Gaussian variance $t$ per coordinate. This can be checked by completing the square on each initial term. With
$P_0(z)=\sum_{j\ge0} z^j/(j!(j+1)!)$, put
$$
 K_t(q,y)=\frac{e^{-(q+y)/(2t)}}{4t^2}P_0(qy/(4t^2)),
 \qquad L_t(y)=R K_t(R^2,y).
$$
The kernel acts against $y\,dy$, is symmetric and composes by adding times. Its [angular integral](../charge-record/geometry.md) averages the four-dimensional heat kernel over the starting sphere. Thus $T_t$ is a self-adjoint contraction in the weight-one norm, $T_uL_t=L_{t+u}$, and $V_F(R)=\langle L_3,F_0\rangle_1=\langle L_2,F_1\rangle_1$.

## A finite-accuracy formula at large radius

For $j=-1,0,1$, define
$$
 J_j=R^{1-2j}\int_0^\infty y^{1+j}L_t(y)L_u(y)\,dy.
$$
Write $d=t+u,\ v=tu/d,\ \alpha=d/(2R^2),\ \beta=2v/R^2$ and $g_d=1/(2\sqrt{2\pi d})$. Thus $0<\beta\le\alpha$. In the calculations $R\ge60000,\ 2\le t,u\le25$.

Let $Z$ have density $2\sqrt z\,e^{-z}/\sqrt\pi$ for positive $z$, and $W=\sqrt{(1-\alpha Z)_+}$. Then
$$
 \begin{aligned}
 J_0/g_d &=\mathbb E W,\\
 J_1/g_d &=\mathbb E W[1+\beta(2-Z)],\\
 J_{-1}/g_d &=\mathbb E W\,\frac{1-\exp[-(1/\beta-Z)]}{1-\beta Z}.
 \end{aligned}
$$
The final factor is used only where $W>0$, with its continuous limiting value at the endpoint.

To derive these formulas, multiply the two averaged Gaussian densities. The radial volume element is $\pi^2 y\,dy$. For two starting vectors of length $R$ with angle cosine $c$, completing the square gives a factor proportional to $\exp[-R^2(1-c)/d]$ times a Gaussian with covariance $vI$ and squared mean length $R^2-2v R^2(1-c)/d$. The density of $c$ is $2\sqrt{1-c^2}/\pi$. Substitution $z=R^2(1-c)/d$ gives $g_d W$ times the displayed density. Equivalently the first expression is $R^3 K_d(R^2,R^2)$.

The extra factors in the next two rows are the normalized mean squared radius and inverse squared radius of that Gaussian. For the inverse, integrate
$$
 \mathbb E e^{-h|m+N|^2}=(1+2vh)^{-2}
 e^{-h|m|^2/(1+2vh)},\qquad N\sim N(0,vI_4),
$$
over $h>0$. The answer is $(1-e^{-|m|^2/(2v)})/|m|^2$ with the continuous value at zero. This proves the third formula including the weight change for pressure.

## Remainder bounds

For each of the three rows,
$$
 \left|J_j/g_d-1-\frac{-3d/8+b_j v}{R^2}\right|
 \le\frac{40d^2}{R^4},
 \qquad b_{-1}=3,\quad b_0=0,\quad b_1=1 .
$$
Here are the error checks. The first three moments of $Z$ are $3/2,15/4,105/8$ by integration by parts. Use $0\le1-W\le\alpha Z$ and $|W-1+\alpha Z/2|\le\alpha^2 Z^2$. These follow by rationalizing the square root below the cutoff and direct comparison above it. The first two row errors are below $4\alpha^2$ and $11\alpha^2$, respectively.

For the inverse, let $H$ be the last factor. On $\beta Z\le1/2$,
$$
 |H-1-\beta Z|\le 2\beta^2 Z^2+16\beta^2 .
$$
Use the geometric remainder and $2e^{-1/(2\beta)}\le16\beta^2$. On $\beta Z>1/2$ with $W>0$, both $H$ and $1+\beta Z$ are bounded by $1/\beta$, giving an error at most $8\beta^2 Z^3$. Taking expectations, including the product error $\alpha\beta\,\mathbb E Z^2$, costs less than $160\alpha^2$. This gives the common displayed bound.

[joint.py](joint.py) sums the signed leading and first correction terms before applying the absolute remainder. In the short preliminary radius check it also uses $J_0\le g_d$ and $J_1\le g_d(1+4v/R^2)$, directly from the expectation forms.

## Negligible cross terms with central profiles

The kernel obeys
$$
 L_t(y)\le R(4t^2)^{-1}\exp[-(R-\sqrt y)^2/(2t)].
$$
For $700000\le R\le745000,\ 2\le t\le25$ this is bounded by $R\exp(-R^2/120+y/60)$, by first weakening the denominator to 60 and then using $(R-\sqrt y)^2\ge R^2/2-y$. A sum with absolute coefficient sum at most 40 is bounded by $10^8$ times this exponential. The same bound works for the remote evaluation after evolving the upper example to time 3, whose largest time parameter is 26. On a disk $r\le3$ the same kernel bound holds at $y=r^2$.

Each central factor used below, including the one-link test for energy and the projected center functional, has absolute value bounded by $10^{10}(1+y)^2 e^{-y/24}$. For Gaussian terms this follows from the coefficient lists and widths. The smallest width in the initial test before propagation is 0.05, with total absolute strength below $10^5$. In the upper example the smallest initial width is 0.02 and the sum of absolute strengths below $10^6$, with the small-width strengths individually far below this bound. More directly, its starting amplitudes are $d_k(k/(k-1))^2$ for the time-one coefficients $d_k$ of [outside.py](outside.py). The fixed near-radius heat kernel follows from the first inequality above with $R=2.92588$.

Even allowing an extra factor $1+y$ for integration, the product has integral bounded by
$$
 10^{18} e^{-R^2/120}\int_0^\infty(1+y)^3 e^{-y/40}\,dy .
$$
The integral is 15,748,840. An additional factor $10^{20}$ for the stated coefficients, normalization, projection and cross terms still leaves less than $10^{-33}$, by [the arithmetic check](../../EVIDENCE.md). The later comparisons reserve $10^{-30}$. For the nominal speed alone beyond 60,000 the explicit Gaussian formula immediately gives the same small allowance.
