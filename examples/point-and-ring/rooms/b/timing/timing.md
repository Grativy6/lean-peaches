# When a reference changes the best time

[Experiment](README.md) · [Verification scope and sources](MAP.md) · 14 December 2026 · Room B

**Claim by hand.** For the clocks and detector laws below, paying for a reference has a unique best time, measured by available charge divided by the least paid threshold. That optimum is later than, equal to or earlier than the free optimum according to whether the reference's uncertainty grows more slowly than, as fast as or faster than $1/U$. The option to keep a prior bound leaves at most two open intervals of successful times. The statement applies even if the best ratio is too low to succeed.

## The two choices

Fix $h,\sigma_0,\kappa>0,\ \rho,\alpha\ge0$. Use $V(t)=\kappa U(t)$, $W(t)=\rho U(t)$ and
$\sigma(t)=\sigma_0(U(0)/U(t))^\alpha$.
At a single time allow the common angle and wave errors of [Work's split](../../shared/ReferencePrice.lean). Define
$$
 m(d)=\kappa\cos(4d)-\rho\sin(4d),\qquad
 q(d)=\kappa\sin(4d)+\rho\cos(4d).
$$
Use angles between zero and the first zero of $m$, at most $\pi/8$. For an existing bound $d_0$ in the live range, keeping it costs a threshold
$D_0(t)=16h^2/(U^2m(d_0)^2)$.
A dead prior contributes no successful times. The best fresh threshold is
$$
 D(t)=\min_{d>0,\,m(d)>0,\ d<\pi/8}
  \left(\frac{\sigma(t)^2}{d^2}+\frac{16h^2}{U(t)^2m(d)^2}\right).
$$
The exact test is $J>D_0$ or $J>D$. A purchased bound weaker than the prior cannot improve the unpaid option. [The static proof](../../shared/ReferenceOptimum.lean) yields the unique minimizer. Its equation, after cancelling factors of $U$, is
$$
 \frac{d^3q(d)}{m(d)^3} = \frac{\sigma(t)^2 U(t)^2}{64h^2}.
$$
The left side increases from zero to infinity with strictly positive derivative since $m'=-4q,\ q'=4m$. Thus $d=d(t)$ is differentiable. The fraction of **the minimum bill** devoted to the reference is
$$
 r(t)=\frac{\sigma(t)^2/d(t)^2}{D(t)}
     =\frac{4d(t)q(d(t))}{m(d(t))+4d(t)q(d(t))}\in(0,1).
$$
It strictly increases with $d$. An actual surplus over the threshold can be assigned to the four probes.

## The battery clock

Use the board's dimensionless time $\tau=2\nu t/b^2$ and loss $k\ge0$. Assume $0<w=2b^2/a\le4$. Then
$$
 x=\frac{1}{1/w+\tau},\quad U^2\propto x^4e^{-x},\quad
 J'=P-kJ,\quad P\propto x^5e^{-x},\quad J(0)=0.
$$
Primes from here on are in $\tau$, and both constants of proportionality are positive. These follow from the [power identity](../../shared/LeakyWork.lean) and $x'=-x^2$. For positive time $0<x<4$, so $L=-(\log U^2)'=x(4-x)>0$.

While the charge rises, put $Z=J'/(LJ)$. It decreases strictly from infinity to zero. Indeed $P'/P=x(x-5)<0$, and $0<J'\le P$ gives
$$
 (\log(J'/L))'=\frac{P'}{J'}-k-\frac{L'}{L}
 \le -k-\frac{x((x-7/2)^2+15/4)}{4-x}<0.
$$
Here $(x-7/2)^2+15/4=x^2-7x+16$. Dividing by increasing $J$ strengthens the decrease. Initially $J'(0)=P(0)>0$ and $LJ\to0$. For $k>0$, $J'$ must eventually cease to be positive since $P\to0$ and a rising $J$ would stay bounded below by a positive number. At any zero $J''=P'<0$, so it crosses only once. For $k=0$, $P/L\to0$ and $J$ stays bounded below away from startup.

## The two maxima

At the minimizing $d(t)$ the term containing $d'(t)$ cancels. The two terms of the bill have logarithmic rates $\alpha L$ and $L$ at fixed $d$. Hence, while $J$ rises,
$$
 (\log(J/D))'=L\,[Z-T],\qquad T=1+(\alpha-1)r.
$$
The prior has the same formula with $T=1$. The paid angle follows $U^{2(1-\alpha)}$ monotonically in its defining equation. Thus $T$ is nondecreasing in time whether $\alpha$ is below or above one. It is positive, and bounded by $\max(1,\alpha)$. The falling $Z$ crosses it exactly once. Once $J$ falls, both ratios decrease. They vanish at infinity because $J$ is bounded by the total outward work and the wave bill diverges.

At the prior's peak $Z=1$, so the paid ratio is rising for $\alpha<1$, stationary for $\alpha=1$ and falling for $\alpha>1$. In particular Work's example $\sigma=h/(10U)$ gives the same time as $JU^2$. This includes a battery with constant leakage. Each strict test gives one open interval or the empty set. Their union gives at most two. We assume no storage of a measured reference, no drift and no observations from other times.

## Where the gap opens

Take $\kappa=\rho=1,\ \alpha=k=0$ and the parameters of the [three readings](README.md). Let $t_0$ maximize $JU^2$ and $p$ be the left endpoint of the successful paid interval. Then $t_0<0.75<p<0.86$. At 0.75, $x=16/7$, $x^5<63$, $e^{-x}<0.102$, $x(4-x)>3.9$ and $J>0.02715$. Thus $Z=(\pi/256)x^5e^{-x}/(LJ)<1$. The [bounds](ClockBounds.lean) and [paid angle bracket](TwoWindows.lean) give $D(0.75)\ge 0.01^2/0.09068^2+16h^2/0.030262^2>0.02716\ge J(0.75)$. The explicit purchase at 0.86 succeeds.

For $s=p,t_0$ define the unique $\theta(s)\in(0,\pi/16)$ by
$$
 m(\theta(s))=\frac{4h}{U(s)\sqrt{J(s)}}.
$$
The right side is strictly below 1 at $p$ because the paid bill there equals the charge and exceeds the perfect-frame wave price. At $t_0$ it is smaller still. Thus $\theta(p)<\theta(t_0)$.

- Below $\theta(p)$ the old dial still works at $p$. The two intervals overlap.
- At $\theta(p)$, the free interval ends exactly at $p$ and the paid interval begins there. Both tests fail only at $p$ between their two outer endpoints.
- Between the two angles, the free interval ends strictly before the paid one starts. At and above $\theta(t_0)$, only the paid interval remains.

Equivalently the critical prior at $p$ is Work's break-even angle evaluated when the optimized paid bill first equals the available charge. Independent numerical estimates give about 6.75182488° and 6.82445215°. The existence of a missed instant uses the exact equalities, regardless of numerical precision.

## Unresolved

The argument uses $w\le4$. For a narrower start the speed may first increase. A real collector, a reference purchased earlier, or independent offsets at each probe would change the optimization.
