# Why a nearly correct turn can still miss a distant ring

[Example](README.md) · [Exact pressure identity](argument.md) · [Checks](MAP.md)

This is a hand argument in the same finite signed Gaussian family as the board. The number of components, initial widths, signed strengths and total energy have **no common cap**. Each constructed flow has positive initial widths and finite energy.

## A ring with small pressure cost

In squared radius $q$, the center-pressure deficit and the energy are
$$
 D_s(F)=\frac12\int_0^\infty F(s,q)^2\,dq,\qquad
 E_s(F)=\frac\pi2\int_0^\infty q F(s,q)^2\,dq .
$$
The extra $q$ in the second integral matters far from the center. Put
$$
 f_m(y)=[4e^{-y}(1-e^{-y})]^m,\qquad m=1,2,\ldots
$$
This lies between 0 and 1 and is 1 at $y=\log 2$. Elsewhere it tends pointwise to zero. The integral of $f_m^2$ tends to zero by domination by $16e^{-2y}$. Substituting $v=e^{-y}$ and integrating the polynomial gives
$$
 \int_0^\infty f_m(y)^2dy=\frac{16^m}{2m\binom{4m}{2m}} .
$$
The binomial expansion uses exactly $m+1$ Gaussian widths.

### A concrete example at time 3

Use $m=n^2$, $L=4n$, and make the time-three angular speed of the added ring
$$
 H(3,q)=\frac1{32L} f_m(q/L^2).
$$
This is attained with initial width $L^2/(m+j)-6>0$ and strength
$(L^2/(m+j))^2\,4^m(-1)^j\binom mj/(32L)$ for $0\le j\le m$. The smallest initial width is 2. Define
$$
 d=D_3(H)/D_3(B)=\frac{16^m}{2m\binom{4m}{2m}},\qquad
 c=Q_3(B,H)/D_3(B)=\frac{L4^m}{6m\binom{4m}{m}} .
$$
The second formula uses $L^2/8=2m$ in the same substitution. Normalize the entire flow by $F=(B+H)/\sqrt{1+2c+d}$. Then $D_3(F)=D_3(B)=1/2048$ exactly and
$$
 I_{3,7}(F)/I_{3,7}(B)=(1+c)/\sqrt{1+2c+d}.
$$
This tends to 1 since $d\to0$ and $0\le c\le\sqrt d$. The reference turn is $1/32$ radian.

Before the common normalization, every radius through $L/8$ has speed at most $1/(32\sqrt e)+1/256<0.023$. At $L\sqrt{\log 2}$ the bump alone contributes $\sqrt{\log 2}/32>0.025$ with the reference sign. So **all** fastest radii exceed $L/8$, unchanged by normalization.

| Added terms | Every fastest radius exceeds | Turn shortfall relative to reference |
|---:|---:|---:|
| 65 | 4 | 7.0247% |
| 257 | 8 | 3.7014% |
| 1,025 | 16 | 1.9028% |
| 4,097 | 32 | 0.9651% |
| 16,385 | 64 | 0.4860% |

[The control](check.py) computes the ratios with exact fractions before displaying decimals, and checks the first case against the full pair sum. Direct floating evaluation of the alternating Gaussian strengths is ill-conditioned. The factorized expression avoids that cancellation.

If instead the turn must be exact and the pressure may err, divide $B+H$ by $1+c$. The pressure ratio becomes $1+(d-c^2)/(1+c)^2$. It approaches 1 **from above**. An exact one-sided upper pressure bound at the reference value would exclude this example.

## Any finite list of ordinary local measurements

**Claim.** Match the reference at an arbitrary finite list of full velocities, center derivatives, and pressures at nonnegative times and radii. Without a separate energy bound, the competitors can have all their fastest radii at time 3 beyond any chosen distance, and arbitrarily high energy at time 1. The same conclusion holds for one center pressure at time $s$ plus finitely many signed turns whose endpoint graph does not connect $s$ to $1+2s$, along with the velocity, center-derivative and positive-radius pressure rows. For multiple center pressures this statement assumes no integral-turn constraints. Repeated or redundant observations are counted only once.

Here are the details.

1. **Build a perturbation invisible in the limit.** Use the pulse above, now at time zero with scale $A/L$ in place of $1/(32L)$. A term $b_j e^{-\lambda_j y}$ of $f_m$ has $\lambda_j=m+j$. Choose $a_j=L^2/\lambda_j$ and $C_j=A a_j^2 b_j/L$. At a fixed finite time $t$,
   $$
   \frac L A H(t,L^2 y)=\sum_j b_j(1+2t\lambda_j/L^2)^{-2}
    \exp[-\lambda_j y/(1+2t\lambda_j/L^2)] .
   $$
   For fixed $m,A$ this tends to $f_m(y)$ as $L\to\infty$, uniformly on compact intervals and in squared integral with weights 1 and $y$. For large $L$ a finite sum of decreasing exponentials with rates at least $\lambda_j/2$ dominates. The unscaled angular speed vanishes uniformly on every bounded time and radius set. At the escaping radius the speed contribution tends to $A\sqrt{\log2}$. The time-one energy grows as a positive constant times $A^2 L^2$. The pressure cost at each fixed measured time tends to $A^2\int f_m^2/2$.

2. **Choose scales in order.** Let $A$ grow, choose $m$ making $A^2\int f_m^2$ arbitrarily small, then choose $L$ large for the finite measurements. Pressure at squared radius $q$ is $-\tfrac12\int_q^\infty F^2$, so its change tends to zero by Cauchy–Schwarz, including the mixed term. The observations of $B+H$ converge to those of $B$, even for any fixed finite list of turn integrals. The perturbations vanish on any prescribed compact disk while the remote speed can exceed the maximum on that disk.

3. **Correct the small differences exactly.** Use finitely many correction widths in $(1,2)$. The linearized observation rows at $B$ are independent after removing redundant rows. For the velocities, center spins and positive-radius pressures, use the [row argument](../axis/finite.md). A center pressure at $s$ contributes a nonzero multiple of $h_s-h_{1+2s}$ in [the notation for turn rows](argument.md). For several pressure times alone these edges form a forest since $s\mapsto1+2s$ is injective and strictly increases time. With one center pressure and several turn rows, keep a spanning forest of the turn graph. Its missing pressure edge is independent exactly when its endpoints are disconnected. Discarded cycle readings are recovered identically by adding and subtracting the retained turns. Hence a square set of correction columns with invertible matrix $J$ exists.

4. **The correction stays small.** At $B+H$ that matrix tends to $J$, since the only variable derivatives are cross-pressure terms against the fixed columns. They vanish for the perturbation by the small pressure cost. The inverse norms therefore remain bounded. The exact residual after correction is $e+J_H z+Q(z,z)$, with fixed quadratic pressure terms and $e\to0$. Iterating $z=-J_H^{-1}(e+Q(z,z))$ contracts a ball of radius $2\|J_H^{-1}\|\,\|e\|$ for small enough nonzero $e$. If $e=0$ take $z=0$. The resulting small coefficients preserve the strict remote speed advantage. Their energy remains bounded, so by the triangle inequality the total time-one energy still diverges.

The same limit construction with a simple pressure normalization works for an exact center-pressure match and any **positive** turn tolerance at any fixed $s$, including the time-one check. It supplies no single flow hiding from all possible future measurements. A fixed finite adaptive path on the reference can be matched by applying the construction to that path.

## Unresolved

The result uses arbitrarily many signed terms. Restrictions on widths, angular momentum, shear, tails or coefficient signs need separate checks. The band guarantee with a supplied kinetic-energy bound remains intact.
