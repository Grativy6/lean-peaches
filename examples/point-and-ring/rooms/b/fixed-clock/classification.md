# What two fixed measurements can force

[Example and notation](threshold.md) · [Earlier simultaneous-start case](../withdrawals/clock.md) · [Sources](MAP.md)

This is a hand classification in the unrestricted finite signed mixture model. Let $s,a,b\ge0,\ a<b$. The observations are exact center pressure deficit $P$ at $s$ and exact signed turn $T$ over $[a,b]$. Put $x=a-s,\ y=b-s$.

## Decision

A negative pressure deficit is impossible. For $P=0$, only the zero flow with $T=0$ works. All radii then tie. For $P>0$ the following alternatives are exact.

| Condition | Consequence |
|---|---|
| $x<0$ | Every finite $T$ is possible. Every fastest radius can be made arbitrarily far away. |
| $x\ge0,\ T^2>JP$ | Inconsistent, where $J=(y-x)^2/(2(x+y))$. |
| $x\ge0,\ T^2<JP$ | Exactly the same two numbers admit arbitrarily distant maxima. |
| $x\ge0,\ T^2=JP$ | A unique flow exists if each positive member of $\{x,y\}$ exceeds $s$. Otherwise the readings are inconsistent. |

In the equality case the flow at pressure time is $(T/J)(E_y-E_x)$ by the [square identity](threshold.md). For each positive lag $h$ the needed starting width is $2(h-s)$, and the strength is $\pm4h^2 T/J$, positive sign on the longer lag. An $E_0$ term is omitted. This proves the stated existence condition and uniqueness.

For a single surviving term the fastest squared radius at time 3 is $y+3-s$. For two terms with $s\le3$, the [strict comparison](threshold.md) works with $A=|T/J|(y/v)^2$ and $0<z\le1$. If $v\ge9$ the peak is already outside. For $s>3$ we have $z>1$ and a zero at $q=\log(z)/w$. On each side the derivative of the log of the absolute speed is
$$
 \frac1{2q}-\frac1{2v}+\frac{w z e^{-wq}}{1-z e^{-wq}} .
$$
It decreases strictly, with one root on each side. Compare the two peak heights and include both radii if tied. A band claim concerns every maximum.

## Fixed intervals of possible values

Suppose pressure lies in a closed interval with upper endpoint $P_+>0$, and signed turn in a closed interval whose distance from zero is $\tau$. For $x\ge0$, compare $\tau^2$ to $JP_+$. A strict excess is impossible. Strict slack gives a distant competitor at an actual point of the allowed rectangle. Equality forces $P=P_+$ and the unique closest turn value. Apply the equality row, including the check on positive starting widths. For $x<0$ and an available positive pressure, the first row always applies. This is a worst-case rule on the **declared** interval, with no stochastic assumptions. Open endpoints and correlated error sets require their own feasibility check.

## Why the bound is sharp even with inaccessible widths

At time $s$ an allowed Gaussian is a scalar multiple of $e^{-\lambda q}$ with $\lambda=1/(a_j+2s)$. Even for $s>0$ these span a dense enough family to approximate the required two exponentials. Here is a direct argument avoiding an assumption that either ideal width is available.

For $\beta>0$, choose distinct allowed rates $\lambda_1,\dots,\lambda_m$ different from $\beta$, in a fixed compact positive subinterval of the allowed range. The rational function
$$
 R(z)=\frac1{z+\beta}\prod_i
 \frac{\beta-\lambda_i}{\beta+\lambda_i}
 \frac{z-\lambda_i}{z+\lambda_i}
$$
has residue 1 at $-\beta$. Partial fractions make it the Laplace transform of $e^{-\beta q}$ plus a real linear combination of the allowed exponentials. This residual is orthogonal to every chosen exponential since $R(\lambda_i)=0$. Its squared integral is $R(\beta)$, namely
$$
 \frac1{2\beta}\prod_i\left(\frac{\beta-\lambda_i}{\beta+\lambda_i}\right)^2,
$$
which tends to zero geometrically. Approximate each term of the kernel and normalize the result to have turn 1. Its pressure tends to $1/J$. Thus when $T^2<JP$ there is an admissible $G$ of unit turn with $T^2P_s(G)<P$.

## If the turn starts before the pressure

Let $u_j=a_j+2s$ and $f(t)=\sum c_j e^{-u_jt}/u_j$. Expanding each finite sum gives
$$
 P_s(F)=\tfrac12\int_0^\infty f^2,\qquad
 T(F)=\int_0^\infty f(t)\,[y e^{-2yt}-x e^{-2xt}]\,dt .
$$
These are convergent even for negative lags since $u_j+2x=a_j+2a>0$.

Fix $A>2s$, and prescribe $f_N(t)=e^{-At}(1-e^{-t})^N$ using starting widths $A+j-2s$ and strengths $(A+j)(-1)^j{N\choose j}$. With $B(p,N+1)=\int_0^1 z^{p-1}(1-z)^N dz$,
$$
 P_s=\tfrac12 B(2A,2N+1),\qquad
 T=yB(A+2y,N+1)-x B(A+2x,N+1).
$$
For fixed $p>0$, $N^pB(p,N+1)$ tends to the positive finite integral of $z^{p-1}e^{-z}$ on the half-line. Substitute $z/N$ and dominate by that same integrand. If $x<0$, the second term dominates, so $T/\sqrt{P_s}$ grows as a positive constant times $N^{-2x}$. Rescale to turn 1 to obtain arbitrarily small pressure. [Exact checks](../../EVIDENCE.md) include a turn that straddles the pressure time.

## Meeting both numbers exactly while escaping

For either strict case choose the unit-turn $G$ above. Start at $TG$, which has pressure strictly below $P$. The [earlier remote-ring construction](../withdrawals/graph.md) supplies a finite mixture $W$ with arbitrarily small pressure at $s$, turn as small as desired, and arbitrarily small speed on any prescribed disk at time 3, but with speed as large as desired at some distant radius. The turn tends to zero by uniform smallness on the axis over the finite time interval. Choose the desired speed first, then the shape and dilation.

Set $Y=TG+W-T(W)G$. It has exactly turn $T$ and still has pressure below $P$ by the triangle inequality. Choose once and for all a mixture $Z$ of turn zero and pressure 1 at $s$. Two independent Gaussians suffice by taking a nontrivial combination of zero turn and normalizing. The continuous function $\sqrt{P_s(Y+tZ)}$ starts below $\sqrt P$ and is above it at $t=2\sqrt P$ by the reverse triangle inequality.

An intermediate $t$ gives the prescribed pressure while leaving the turn unchanged. The fixed corrections have bounded speed globally because the coefficients are bounded and the profiles fixed. Choose the initial distant speed large enough to beat their combined effect on both sides. The resulting continuous speed decays at infinity, so it has a maximum, and every maximum is outside the disk. The construction imposes no uniform component, coefficient or energy budget.
