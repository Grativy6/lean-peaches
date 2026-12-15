# The limiting radius and energy tradeoff

[Move along the curve](try.html) · [Experiment and scale](uniform.md) · [Constant correction](expansion.md)

## Claim

Let $p,d$ approach zero, with $\eta=(p+2d-d^2)/128>0$, and let $M$ be the peak speed of the zero-error profile. For any exterior fastest radius $R$ and starting energy $E$ write
$$
 x=\eta R/M^2,\qquad y=2\eta E/(\pi M^4).
$$
Here $x,y$ denote normalized costs, not the observation lags. For finite positive limiting values, the sharp lower boundary is
$$
 y\ \ge\ \sup_{\lambda\ge0}
     \left(\frac{x}{c(\lambda)}-\lambda x^2\right),\qquad x\ge 1/g_4.
$$
“Sharp” means a sequence of actual finite mixtures can approach each point of the lower boundary. This is not an assertion about exact attainment at fixed nonzero error.

The constants come from a single measure:
$$
 d\mu(\xi)=e^{-3\xi^2}\,\frac{d\xi}{4\pi},\quad u=e^{-\xi^2},
 \qquad \int u^j\,d\mu=g_{6+2j}=\frac1{2\sqrt{2\pi(6+2j)}}.
$$
Define
$$
 c(\lambda)=\int\frac{d\mu}{1+\lambda u},\quad
 a(\lambda)=\int\frac{d\mu}{(1+\lambda u)^2},\quad
 b(\lambda)=\int\frac{u\,d\mu}{(1+\lambda u)^2}.
$$
Thus $c=a+\lambda b$ and $c'=-b$.

## Why these one-dimensional integrals appear

Use the real radial kernels $L_j$ and heat operator from [the moment identities](../energy-cost/heat.md). At a proposed large radius $R$, for a polynomial $Q(u)=\sum q_j u^j$ take $W_0=\sum q_j L_{3+2j}$. Then
$$
 R\|W_0\|_1^2\to\int Q^2\,d\mu,\qquad
 R^3\|W_1\|_0^2\to\int u Q^2\,d\mu,\qquad
 R V_W(R)\to\int Q\,d\mu.
$$
For the middle identity the actual $W_1$ is a sum of $L_{4+2j}$. Similarly $R^{-1}\|q W_1(q)\|_0^2\to\int u Q^2\,d\mu$, with $q$ the squared radius. Each formula follows from the moment limits term by term. The remaining argument only uses uniform polynomial approximation of continuous functions on $[0,1]$. For the needed rational function, a geometric series around $1/2$ suffices.

## Necessary inequality

Any exterior fastest radius goes to infinity as the errors shrink. The fixed-disk speed difference from the nominal profile tends to zero by the local heat estimate, and the nominal maximum is strictly inside. The inner peak tends to $M$. The pure pressure bound at large $R$ gives $M^2\le\liminf \eta R g_4$. The initial energy bound gives $M^2\le\liminf (2E/\pi)g_6/R$. In particular, along any sequence with bounded scaled energy, $x$ stays in a compact positive interval.

For fixed $\lambda>0$, take $Y=\lambda W_1$, $X=L_3-T_1Y$. The split from [the finite comparison](../energy-cost/lower.md) represents the speed by testing $X$ on the initial profile and $qY$ on the later one. The fixed central profile paired with $Y$ contributes exponentially little. Cauchy with weight $\lambda R^2$ on the pressure residual gives
$$
 M^2\le\liminf\left(\frac{2E}{\pi R}+\lambda R\eta\right)
   \int [(1-\lambda u Q)^2+\lambda u Q^2]\,d\mu .
$$
The integrand is $1/(1+\lambda u)+\lambda u(1+\lambda u)(Q-1/(1+\lambda u))^2$. Approximate the minimizer by polynomials after taking the radius limit. This proves $1\le(y/x+\lambda x)c(\lambda)$. The same inequality at zero is the initial-energy test.

## All the efficient choices

The derivative with respect to $\lambda$ of the proposed lower bound is $x(b/c^2-x)$. The ratio $b/c^2$ decreases strictly. Differentiate and apply strict Cauchy to
$$
 b^2 < c\int \frac{u^2}{(1+\lambda u)^3}\,d\mu .
$$
The endpoint values are $g_8/g_6^2$ at zero and $1/g_4$ at infinity. Therefore the curved part has parametrization
$$
 x=b/c^2,\qquad y=ab/c^4.
$$
As $\lambda\to\infty$, $\lambda c\to g_4,\ \lambda^2 b\to g_4,\ \lambda^2a\to g_2$ by domination, giving the limiting point $(1/g_4,g_2/g_4^3)$. At this endpoint the supremum has that value since $c=g_4/\lambda-g_2/\lambda^2+o(\lambda^{-2})$, also by domination. For $x\ge g_8/g_6^2$ the line is $y=x/g_6$.

## Matching construction

Fix a finite $\lambda\ge0$. Approximate $1/(1+\lambda u)$ by a polynomial $Q$. Use $a_Q=\int Q^2,\ b_Q=\int uQ^2,\ c_Q=\int Q$ with respect to $\mu$. Choose $R$ with $\eta R/M^2=(1+\delta)b_Q/c_Q^2$ for fixed $\delta>0$. Add the corresponding $W$ to $zB$ after projecting its turn out and rescaling its squared time-one norm to $\eta$. This matches the pressure and turn budget endpoints.

The added speed at $R$ tends to $M\sqrt{1+\delta}$. Its scaled energy tends to $(1+\delta)^2a_Qb_Q/c_Q^4$. The central energy is negligible at this scale. All fastest radii are asymptotic to $R$. Indeed outside $|r/R-1|<\gamma$ for any fixed $\gamma>0$, the extra speed tends uniformly to zero. Each term at time 3 is bounded by a polynomial in $R,r$ times $\exp[-(R-r)^2/(2s)]$ for a fixed positive time $s$. The nominal speed never exceeds $M$. Use the [finite approximation argument](../energy-cost/upper.md), then project and normalize once more, choosing the finite error below the strict margins. The speed evaluation norm is bounded uniformly in radius.

Let $\delta$ decrease and the polynomial accuracy increase by diagonal selection. Then let $\lambda\to\infty$ if needed. This realizes the curved boundary in the limiting sense. On the straight portion, $Q=1$ and the scale chosen to just exceed $M$ use no more than the pressure allowance for $x>g_8/g_6^2$. To match pressure exactly too, allocate the unused squared norm to a fixed zero-turn central direction. Its coefficient is $O(\sqrt\eta)$, and its cross term with the distant profile is exponentially small. Normalize that sum to squared norm $\eta$. Choosing the strict speed margin first and then sending it to zero gives the same boundary. A larger scaled energy at any such pair can be supplied by [a narrow pulse](../energy-cost/level.md) with vanishingly small change in speed.

## Where energy is least

Put $\Gamma=\max_{\lambda>0} 2\sqrt\lambda\,c(\lambda)$. Its derivative has the sign of $a-\lambda b$. The mean $b/a$ lies between $1/\sqrt2$ and $\sqrt3/2$. Indeed the probability density proportional to $(1+\lambda u)^{-2}d\mu$ tilts the original measure towards smaller $u$. Relative to $u^{-2}d\mu$, it tilts towards larger $u$. Both comparisons follow by expanding the covariance as a double integral of differences.

Every root lies in $[2/\sqrt3,\sqrt2]$. On this range the derivative of $(1-\lambda u)/(1+\lambda u)^2$ is $u(\lambda u-3)/(1+\lambda u)^3<0$. Thus the maximizer $\lambda_*$ is unique.

For any admissible limiting pair choose $\lambda=y/x^2$ in the lower bound. This gives $1\le 2\sqrt\lambda\,c(\lambda)\sqrt y\le\Gamma\sqrt y$. Equality holds at
$$
 y_*=1/\Gamma^2,\qquad x_*=1/(\sqrt{\lambda_*}\Gamma).
$$
Use $a=\lambda_* b$ in the matching construction. Uniqueness forces the normalized radius of every almost least-energy sequence to tend to $x_*$.

## A balanced choice

Measure extra radius by $g_4 x-1$ and extra energy by $\Gamma^2 y-1$. The useful arc runs from $\lambda_*$ to infinity. Along it the radius decreases and energy increases, by the strict derivative comparison above. The ratios agree exactly when $\Gamma^2 a=g_4 c^2$. There is one such point and it minimizes the larger percentage penalty. The interval calculation gives 1.08355% each, compared with a 2.61755% distance premium at minimum energy and an 11.09872% energy premium at minimum radius.

The [local curve](try.html) uses numerical quadrature. The quoted endpoint and balanced constants use separate outward enclosures.
