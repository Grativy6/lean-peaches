# A ceiling on every single velocity reading

[Instrument](README.md) · [Successful designs](lower.md) · Verified arithmetic

**Claim.** Supply exact reference kinetic energy at time 1. A single signed tangential speed at any nonnegative time and radius, even spending all the lossless reference charge available by then, cannot guarantee the open band $(1,3)$ on all reference-compatible reports when $h\ge0.0009342$. The [lower argument](lower.md) shows success at $0.0009341$. We compare the tolerable model constant $h$. We do not assume an optimizing location exists.

The bad candidate can depend on the selected measurement. In each case it has exactly the supplied energy. A gap strictly below $2h/\sqrt{J(c)}$ is enough. Its midpoint can be reported in both worlds. Tangential velocity is the whole velocity up to the known direction, so taking any other unit projection cannot improve the gap.

## 1. Five finite sequences describe the limiting competitors

Use the [normalized energy coordinates](lower.md). For a finite vector $X$ put $f_X(w)=\sum X_n w^n/n!$. Divide each integer row in [upper.py](upper.py) by $\sqrt{\sum(n+1)X_n^2}$ so it has norm one.

- In row 1 the radial derivative $(1-2w)f_X(w)+2w f'_X(w)$ is strictly positive on $0\le w\le9/8$. The boundary value is above $1.24\cdot10^{-7}$. Speed rises from zero and continues to increase just past radius 3.
- For rows 2 through 5 the squared speed $w e^{-2w}f_X(w)^2$, up to the common factor, is beaten at a particular exterior radius on the entire interval $0\le w\le9/8$. The exterior radii are 5.39955, 3.76, 4.68 and 4.99. To verify a tight inequality the checker uses the derivative $e^{-2w}f_X(w)((1-2w)f_X(w)+2w f'_X(w))$ throughout a box.

Each row thus has some finite exterior velocity strictly larger in magnitude than every velocity through radius 3. The first two rows come from projecting a trial meter onto a zero derivative at radius 3, or equal and opposite speeds at two radii, followed by rounding and a small adjustment of the constant for strictness. Neither the search nor a supposed optimality of those projections enters the verification.

## 2. What a chosen meter sees

Write
$$
 y=\frac{2}{1+c},\qquad z=\frac{r^2}{2+2c},\qquad p=2y-1.
$$
Here $c$ is the read time and $r$ its radius. The reference speed and charge are
$$
 v_0=(y/4)^{3/2}\sqrt z\,e^{-z},\qquad
 J=\frac{\pi}{256}\left[(6+12y+12y^2+8y^3)e^{-2y}-142e^{-4}\right].
$$
This follows from the board's [work integral](../../shared/ChargeClock.lean). The variable $z$ here is the spatial exponent at the reading time.

For a finite coordinate vector the speed relative to reference is $W_X=\sum X_n b_n$ with generating function
$$
 \sum b_n x^n=(1+px)^{-2}\exp\left(\frac{2yz\,x}{1+px}\right).
$$
This follows by substituting $a=(2+6x)/(1-x)$ in a single Gaussian and removing the moment factor $(1-x)^2$. Only its Taylor coefficients at zero are used. In particular when $c\le1$ we need no continuity of a backward measurement on the entire energy space. The recurrence in the checker follows by differentiation with $b_{-1}=0,b_0=1$.
$$
 b_n=(2yz/n-2p)b_{n-1}-p^2 b_{n-2}.
$$

## 3. The verified inequality

Let $M(y,z)=\max |W_X|$ over the five normalized rows. The inequality to check is
$$
 U(1-M)_+^2 < 0.0009342^2,\qquad U=J\,v_0^2/4.
$$
For $z\ge5$, $z e^{-2z}$ is decreasing, $0\le y\le2$, $J\le J_\infty$, and the inequality already holds with $M=0$.

The remaining rectangle $[0,2]\times[0,5]$ is covered by rational bisection. The checker first tests $U$ alone. Then it tests direct interval bounds on any $|W_X|$. For finer boxes it uses signed $W_X$ or the convex combination $0.14 W_1+0.86 W_2$ as a lower bound $L\le M$. The ordinary square $(1-L)^2$ dominates $(1-M)_+^2$. The checker bounds $U(1-L)^2$ by its value at a center plus both interval partial derivatives times coordinate displacements. The derivatives come from the displayed recurrence and $dJ/dy=-\pi y^3 e^{-2y}/16$. Direct and centered bounds are valid everywhere in each accepted box. The [run](../../EVIDENCE.md) made 4,956 splits and certified all 4,957 leaves at depths up to 24. Approximate normalizations and transcendental values are enclosed by [directed arithmetic](arith.py).

## 4. Why a limiting row is enough even with exact energy

Fix one probe. The cases of zero radius or zero available charge are immediate since the reference and the [width-14 example](../aperture/noise.md) share the energy. Otherwise choose a row realizing $M$, negate it if needed and scale by a positive factor at most one to bring its relative reading to $\min(M,1)$. This keeps the exterior advantage strict. Its gap from the reference is now strictly below $2h/\sqrt J$.

If the rescaling reduced its energy, add two sufficiently high adjacent coordinates orthogonal to the measurement row on those two coordinates, with the length needed to restore unit energy. This is always possible by dimension. Such coordinates affect time-three velocity by arbitrarily little on any fixed bounded radius interval, by the factorial denominators and the unit energy bound. In particular the strict exterior advantage survives on the compact interval containing the witness and all radii through 3. The reading has not changed.

Finally approximate the resulting finite vector by physical signed Gaussian mixtures. For each $n$, the direction with only coordinate $n$ equal to one is the $n$-th derivative of $(1,x,x^2,\ldots)$ at zero divided by $n!$. Ordinary finite differences converge in energy norm, since the vector power series converges in that norm for $|x|<1$. Each difference uses genuine positive widths for sufficiently small step. The scalar probe generating function is analytic near zero for the fixed $c,r$, so its finite differences converge simultaneously, even for early probes. Speeds converge uniformly at time 3 on the compact comparison interval by the bounded norms of their evaluation vectors. Renormalizing each approximant to unit energy preserves both strict inequalities for sufficiently small steps.

Thus actual finite mixtures can produce the conflicting report. [The direct computation](physical.py) checks the translation into physical velocities by solving a rational Vandermonde system and normalizing via the original cross-energy formula. The approximation argument proves the quantifier over all single probes.

## Unresolved

The five witnesses are an upper bound for one chosen velocity measurement. A second reading has to be matched by the same flow. The choice of competing flow cannot be made independently at different positions.
