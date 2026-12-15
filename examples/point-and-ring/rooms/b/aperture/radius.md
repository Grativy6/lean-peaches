# The clock that best locates the fastest ring

[Overview](README.md) · [Energy and measurement coordinates](moments.md) · [Rational controls](enclose.py)

**Hand result with rational enclosures.** Use energy at time 1 and opposite velocities at radius ½ at one known common time $c\ge0$, all equal to their exact reference readings. Minimize over $c$ the largest possible absolute displacement of a fastest radius at time 3 from 2. The best time lies in $(2.9366644915,2.9366644920)$. Its worst radius error lies in $(0.00012430626,0.00012430629)$. All calculations refer to the finite signed mixtures with no fixed cap on their number of widths. The interval endpoints below refer to infima and suprema.

## 1. Keep one coordinate system while the clock moves

Use the [power moments](moments.md) with fixed $s=1,d=4$, even if the instrument moves to a different time. The normalized reference is $e_0=(1,0,\ldots)$, and $\|X\|^2=\sum(n+1)X_n^2=1$. For $w=r^2/8$ write $f(w)=\sum X_n w^n/n!$. The time-three signed tangential speed is
$$
 \frac{\sqrt8}{64}\sqrt w\, e^{-w} f(w).
$$
The sign of its radial derivative is the sign of
$$
 G(w)=(1-2w)f(w)+2w f'(w).
$$
The target is the maximum of the **absolute** speed.

Let $p=(3-c)/(1+c)$, $k=(1+p)^2/32$. On the vector $(x^n)$ for a single component, divide the aperture reading by its reference value. Substituting $x=(a-2)/(a+6)$ gives the linear functional with generating function
$$
 b(x)=(1+px)^{-2}\exp(kx/(1+px))=\sum_{n\ge0} b_n x^n.
$$
Indeed $a+2c=2(1+c)(1+px)/(1-x)$. For $c>1$, the function is analytic beyond the unit disk and identifies a continuous functional $L(X)=\sum b_nX_n$. Its squared norm $N=1/\rho^2$ comes from [the energy calculation](moments.md) with $z=1/[16(c-1)]$. The norm is independent of the choice of moment coordinates because they preserve the same physical energy on a dense subspace. The two constraints are $L(X)=1,\ \|X\|=1$.

## 2. Why the stationary root controls the global maximum

For the trial times and the search interval $I=[2.93620,2.93680]$, the energy check gives $\|X-e_0\|<0.045$. On $I$ it suffices to check the endpoints since the energy discrepancy decreases then increases. In the units with the speed prefactor removed, the uniform error is at most $0.045/2$. Indeed Cauchy–Schwarz gives the multiplier $\sqrt{wP(w^2)}e^{-w}\le1/2$. For this bound, compare $wP(w^2)$ termwise with $\sinh(2w)/2$ using $\binom{2n+1}{n}\le 2^{2n}$ since the two middle binomial coefficients agree.

The reference value at $w=1/2$ is above 0.42. Outside $(0.2,1)$ it is below 0.37 by differentiation and the two endpoint checks. The gap exceeds twice the maximum error, so all maxima are interior. On that interval each of $|f-1|,|f'|,|f''|$ is at most $0.045 e^w<0.135$ by bounding every coefficient of the difference by 0.045. Thus $f>0$, and
$$
 G'=-2f+(3-2w)f'+2w f''\ \le -2+5(0.135)<0.
$$
Every feasible profile has exactly one fastest radius. This also holds in the completed sequence space, where the formulas define continuous analytic speed profiles on the bounded interval.

## 3. Exact endpoint test

Write $S=\|G_w\|^2$ for the squared norm of the derivative functional and $C=\langle L,G_w\rangle$ for its cross term. With $P$ as in [the moment argument](moments.md), direct expansion gives
$$
 \begin{aligned}
 S&=(1-4w+8w^2)P(w^2)-8w^3P'(w^2),\\
 C&=e^{-pw}\{[1-2(1+p)w]P(kw)+2kw P'(kw)\}.
 \end{aligned}
$$
For $S$, square the coefficients $(1+2n-2w)w^n/n!$, divide by $n+1$ and use $\sum n(n+1)t^n/(n!(n+1)!)=tP(t)$. For $C$, expand $b(x)$ to get $\sum b_n w^n/(n+1)!=e^{-pw}P(kw)$, then apply $1-2w+2w\,d/dw$.

Write a feasible unit vector as the representing vector of $L$ divided by $N$, plus a perpendicular vector of length $\sqrt{1-1/N}$. The smallest and largest possible derivatives have values
$$
 C/N\ \pm\sqrt{(1-1/N)(S-C^2/N)}.
$$
Their respective **signs** equal those of $H_\pm=C\pm\sqrt{(N-1)S}$. This follows by squaring only when the two contributions oppose. The smallest feasible peak radius solves $H_-=0$, and the largest solves $H_+=0$. Each extremal derivative decreases strictly through zero by the uniform slope bound. Finite mixtures approach both extremes by the exact-constraint approximation in [the moment argument](moments.md) and continuity of the roots. [physical.py](physical.py) independently constructs close examples in eleven original Gaussian widths.

## 4. Exclude every other time

**Outside $I$, including $c\le1$.** The first coefficient $b_1=k-2p$ increases from $-5.5$ toward 2 with $c$. Outside $I$ one has $|b_1|>0.00014$. In the span of the first two moment directions consider
$$
 X_0=(1-b_1^2/2)/(1+b_1^2/2),\quad X_1=b_1/(1+b_1^2/2),\quad X_{n\ge2}=0.
$$
This has unit norm and unit measurement. Here $|X_1|>0.000139$ by minimizing on the two endpoints of the allowed magnitude range. For $|r-2|\le0.00012430629$, one has $|1-2w|<0.000125$ and $(3-2w)w>0.999$. Hence $G=(1-2w)X_0+(3-2w)wX_1$ cannot vanish there.

This witness uses only a limit of **two actual widths**. Let $v(x)=(1,x,x^2,\ldots)$ and $h_x=(v(x)-b(x)e_0)/x$ for small $x\ne0$. This finite combination has zero measurement, and $h_x\to e_1-b_1e_0$. Reflect $e_0$ by subtracting $2\langle e_0,h_x\rangle h_x/\|h_x\|^2$. Both readings are exact, and the limit is the displayed vector. The slopes converge uniformly on the band. Each sufficiently close finite witness has a nonzero speed derivative throughout the band, and its nonzero absolute maximum occurs elsewhere. This construction uses only $b(x)$ near zero, so it also works when the measurement is too early to give a continuous functional on the energy space.

**Within $I$.** Let $a_L=0.00012430626$, $a_U=0.00012430629$, and $c_0=2.93666449174$. For each tolerance $a$ in this interval the necessary and sufficient conditions for all peak radii to be in the closed band are
$$
 H_-(c,2-a)\ge0,\qquad H_+(c,2+a)\le0.
$$
The arguments here denote time and radius with $w=r^2/8$ substituted. Both test functions increase with $c$ on these two strips. [enclose.py](enclose.py) differentiates the displayed formula for $C$, uses $N'/N=-2D/(c-1)$ from [the energy clock](moments.md), and verifies $C'-\sqrt S\,|N'|/(2\sqrt{N-1})>0.049$ on six rational subintervals. A lower bound for $N-1$ uses the global energy optimum. Series remainders and all interval endpoints are rounded outward.

At $a_L,c_0$ the first sign is negative and the second positive. Every earlier time in $I$ thus fails the first condition and every later one fails the second. At $a_U,c_0$ both conditions hold strictly. At the same larger tolerance, times up to 2.9366644915 fail the first and times from 2.9366644920 fail the second. The radius endpoints are continuous by their unique strictly crossing derivatives. Compactness of $I$ gives a minimum. It is interior, and both inequalities must bind there, since otherwise a small time change gives slack on both sides by strict monotonicity. This also gives uniqueness.

## Unresolved

The optimal time for the absolute-radius question differs from the energy-optimal time. We have not minimized interval width over clocks. Finite noise introduces a different optimization, with one [fixed-time price](noise.md) checked here.
