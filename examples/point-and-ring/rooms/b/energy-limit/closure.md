# What happens at the threshold itself?

[Finite descent](edge.md) · [Experiment and estimates](uniform.md) · [Lean steps](Descent.lean)

With the stated positive error budget, the following three infima are equal:

1. Energy of an outside competitor among the permitted finite signed mixtures.
2. Energy of a finite competitor meeting both numerical budget endpoints **exactly** and strictly beating the entire inner disk.
3. Energy of an outside competitor in the initial energy-norm closure of the finite mixtures.

The third is attained. The first two are not. This distinction concerns admissibility of the initial data.

## Existence in the closure

Use [the notation and uniform estimates](uniform.md). Complete the finite initial profiles in $\|\cdot\|_1$, the norm with weight $y\,dy$. We only extend the heat observations to this Hilbert space. The time-one map into ordinary $L^2(dy)$ is bounded by the [previous kernel argument](../energy-cost/upper.md). Evaluation of signed speed at time 3 is continuous as a linear functional, with norm depending continuously on radius, by the [heat semigroup identity](../energy-cost/heat.md). In particular the representing vectors are norm-continuous since their pairwise products are $rsK_6(r^2,s^2)$. The evaluation norm goes to zero at infinity.

Choose a minimizing sequence in the closure with $tE\le23764.2$. Such a sequence exists by the strict upper bound. The sequence is bounded in the initial norm. Pass to a weakly convergent subsequence. For example take the closed span of the sequence, extract a diagonal subsequence on a countable orthonormal basis, and use the uniform squared norm bound to get a square-summable limit. Approximation by finite basis sums gives weak convergence.

Along a further subsequence the exterior maximizing radii converge within the [compact comparison window](uniform.md) and their signs are fixed, say $\sigma$. At the moving point, weak convergence suffices because the evaluation vectors converge in norm. Every fixed-point comparison passes to the limit. The turn is continuous under weak convergence. The energy and pressure are weakly lower semicontinuous, because they are squared norms of bounded linear images up to positive constants. We obtain a minimizer $F$ in the closure, with an exterior maximizing radius $R$.

## All three constraints bind

- If the signed turn were strictly above the lower bound, multiplying the entire profile by a positive factor slightly below one would keep the comparison and reduce energy.
- If any exterior point strictly beat the inner disk, a small movement toward $zB$ would preserve both measurement inequalities by convexity. The starting norm of $zB$ is strictly smaller. This would lower the cost while keeping the strict gap.
- If the pressure bound were slack, the cheaper fixed-radius comparison below would lower energy by a small convex step. Continuity would preserve the slack.

Thus the minimizing profile has $P=(1+p)/256,\ T=z/16$ and a tie of the inner maximum with an exterior one. The [local derivative bounds](edge.md) give one inner maximizer $s\in(2.9,3)$, including in the closure.

### A cheaper comparison when pressure is slack

With $720000<tR<737000$, add to $zB$ the initial profile
$$
 \sigma\,0.04082\, R L_3/g_6
$$
and remove the added turn by subtracting its value times $16B$. It is admissible in the closure by the earlier heat-kernel approximation. The normalized weight-one pairing at $R$ is between $g_6(1-6/R^2)$ and $g_6$ by [the moment bound](../energy-cost/heat.md). All couplings to fixed central profiles and the inner disk are negligible by the same angular Gaussian tail as in [the uniform check](uniform.md). This gives signed speed in direction $\sigma$ greater than 0.04081 at $R$, beating the inner disk. The scaled energy is bounded by
$$
 0.298+\frac\pi2(0.04082)^2\,737000/g_6+10^{-30}<23700
$$
by [the checked comparison](../../EVIDENCE.md). This is strictly below the uniform lower bound. It need not meet the pressure constraint by itself. If the minimizer has slack, every sufficiently small convex step towards this comparison does meet it. The inequalities $\sigma V(R)\ge\pm V(r)$ on the disk are linear, so the step preserves them.

## Getting back to finite competitors with the exact pair

First obtain a strict competitor at this **same** $R,\sigma$ with a little pressure slack, without trying to keep its initial cost down. At time 1 use
$$
 zB_1+\sigma\,0.999\sqrt\eta\,G_R/\|G_R\|_0,
 \qquad G_R(y)=R y K_2(R^2,y).
$$
Project the added part to zero turn by subtracting its component along $K=16B_1$. The residual squared norm is at most $0.999^2\eta$. Its far speed contribution before projection is at least
$$
 0.999\sqrt{\eta_0 g_4\,720000(1-10/720000^2)}>0.04098 .
$$
This follows from the actual enclosed lower value. The turn projection, inner disk contribution and nominal distant tail are negligible. Approximate this time-one profile in ordinary $L^2$ by actual finite mixtures. Truncating the kernel series gives a polynomial times $e^{-y/4}$. Replace each polynomial variable $y$ by $(1-e^{-hy})/h$ with $h>0$ sufficiently small that all new rates are below $1/2$. Those rates give positive starting widths. The approximation converges in norm by exponential domination, first for the series and then for the polynomial replacement. The turn can again be corrected exactly using $16B$. The evaluations on the inner disk and at the fixed $R$ are bounded functionals on this time-one space. Hence a finite strict comparison $zB+W$ exists with $T(W)=0$ and $\|W_1\|_0<\sqrt\eta$.

Write the minimizing profile as $zB+V$, so $T(V)=0,\ \|V_1\|_0=\sqrt\eta$. For the linear functional $\psi(U)=\sigma V_U(R)-V_U(s)$ we have $\psi(zB)<0,\ \psi(zB+V)=0,\ \psi(zB+W)>0$. Take
$$
 a=\langle W_1,V_1\rangle_0/\eta<1,\qquad D=W-aV .
$$
Then $D_1$ is orthogonal to $V_1$, $T(D)=0$ and $\psi(D)>0$. This is [tangent](Descent.lean). Use the corrected profile
$$
 zB+\sqrt{\eta}\,\frac{V+\delta D}{\|V_1+\delta D_1\|_0}.
$$
Its readings are exact. The multiplier is $1+O(\delta^2)$ by [normalized](Descent.lean). At small positive $\delta$, the [unique-inner-peak argument](edge.md) gives a strict gap against the entire disk. Its energy tends to the minimum in the closure.

For each such $\delta$, approximate the residual in the initial norm by finite mixtures. Remove its turn component and rescale its time-one norm to $\sqrt\eta$. Both operations are continuous near this residual because $\eta>0$. The corrected approximations have the two readings exactly and retain the strict gap when sufficiently close. This proves equality of the three infima.

## Which answer does the boundary support?

[Finite descent](edge.md) excludes every finite minimizer. At energy exactly $E_*$ a finite flow satisfying these constraints must therefore have all fastest radii in the open band. The relaxed minimizer is different. It attains a tie.

For any $E>E_*$ choose a strict finite competitor with the exact readings and lower energy, then [raise its energy continuously](../energy-cost/level.md) to $E$ without losing the gap. An inside example at the same readings starts from $zB_1+\sqrt{\eta xy/2}(E_x/x-E_y/y)$, using $x=21/16,\ y=77/16$. Its energy is below 1, by the triangle inequality and the two single-term energy formulas. Its two widths ensure the inside verdict. The same padding construction adds just one more width, so the [earlier count guarantee](../fixed-clock/rounded.md) preserves that verdict at any higher prescribed energy.

Consequently the finite failure energies form the open half-line $(E_*,\infty)$, even at the exact pair. [exact_boundary](Descent.lean) checks this order-theoretic implication from improvement, nonemptiness, a lower bound and padding.
