# What the complete clock determines

[Setup](example.md) · [Exact finite obstruction](finite.md) · [Analytic implications in Lean](Ramp.lean) · [CLEAN PEACHES translation](Infinite.lean)

Let the positive rate on the fixed annulus be $\beta(t)=e^{-1/(32t)}/100$ for $0<t\le2$. Keep any infinitely many **distinct** cumulative levels at known times in this active interval. Within the model of finite real Gaussian mixtures, equal exact records imply the initial profiles agree up to sign, absorbing the square root of each constant positive gain into its own profile. Linear evolution and quadratic work make those the natural ambiguities. They preserve the set of fastest radii.

The argument uses the gentle start. The flatness lets us recover information about the unforced flow even while measuring the loaded flow.

## 1. A difference of records is analytic at positive active times

For this step extend the active law beyond 2, regardless of the actual shutoff. All readings through 2 remain the same. Write $V$ for multiplication by the fixed annulus indicator. The bounded solution from an initial field $f$ satisfies
$$
 U_t f=S_t f-\int_0^t S_{t-s}\beta(s)V U_s f\,ds.
$$
To see analyticity directly, use the heat kernel in four dimensions with complex time $z$ in the right half-plane. Its absolute integral is $(|z|/\Re z)^2$, by Gaussian integration. Expand the last equation by iteration. For $n$ insertions the term is
$$
 (-z)^n\int_{0<s_1<\cdots<s_n<1}
 S_{(1-s_n)z}\beta(s_n z)V S_{(s_n-s_{n-1})z}\cdots
 \beta(s_1 z)V S_{s_1 z} f\,d\mathbf s .
$$
The term with zero insertions is $S_z f$. Each factor $|\beta(s_j z)|\le.01$. On compact subsets of the half-plane the terms are bounded by $\|f\|_\infty C^{n+1}(.01|z|)^n/n!$, with $C$ the maximum absolute kernel integral there. For each interior simplex point the spatial Gaussian integrals are holomorphic by local domination. The uniform bound lets one interchange contour and simplex integrals and sum the locally uniformly convergent series. At real time the series gives the integral equation by iteration, including its vanishing factorial remainder.

For two gain-adjusted profiles $f,h$, let $Z$ be their cumulative work difference and
$$
 P(t)=\pi\int_a^b q[(U_t f)^2-(U_t h)^2]\,dq,\qquad
 F(t)=\pi\int_a^b q[(S_t f)^2-(S_t h)^2]\,dq.
$$
Use algebraic squares for the complex continuation. Thus $P$ is analytic on the positive axis and $Z'=\beta P$ makes $Z$ analytic there as well. Both cumulative records start at zero.

## 2. Recover the free comparison

There is a cluster point of the sample times in $[0,2]$. If positive, analytic uniqueness forces $Z=0$ for all positive times of the extended experiment. If zero, $Z$ already has zeros arbitrarily close to zero from above. In either case Rolle's theorem gives zeros of $P$ arbitrarily close to zero from above since $\beta(t)>0$ there.

Heat contraction gives
$\|U_t f-S_t f\|_\infty\le t\beta(t)\|f\|_\infty$,
and likewise for $h$. Hence $(P(t)-F(t))/t^n\to0$ at zero from above for every nonnegative integer $n$. In contrast, $F$ is analytic **at** zero because the initial mixture has finitely many strictly positive widths. It is analytic on the whole nonnegative axis by the explicit free formulas on a bounded annulus.

If $F$ had a first nonzero Taylor coefficient of order $n$, then $P(t)/t^n$ would tend to that nonzero coefficient. Its zeros rule this out. Therefore $F=0$ near zero and by analyticity everywhere on the nonnegative axis. [Ramp.lean](Ramp.lean) proves these implications from the regularity, switching, accumulation and flatness hypotheses.

## 3. Eventually each nonzero free mixture has one sign on the annulus

For a nonzero combination of distinct widths $g=\sum c_i f_{d_i}$, let $M_j=\sum_i c_i d_i^j$. Some moment through order one less than the number of distinct widths is nonzero. Indeed, testing against the polynomial that is one at a chosen width and zero at all the others would otherwise give each coefficient zero.

Set $z=1/(2t)$. For small $z$,
$$
 z^{-2}S_tg=\sum_i c_i(1+d_i z)^{-2}
                 \exp[-qz/(1+d_i z)].
$$
This expansion converges uniformly for $q\in[a,b]$ on a sufficiently small closed disk about zero. If $j$ is the first nonzero moment, its leading term is $(-1)^j(j+1)M_j z^j$. Every contribution involving a positive power of $q$ at that degree uses a lower moment and vanishes. Thus the sign is eventually constant and nonzero across the annulus.

If both $f-h$ and $f+h$ were nonzero, the product of their free evolutions would eventually have a constant nonzero sign there. Its weighted integral is precisely $F(t)$, a contradiction. So $f=h$ or $f=-h$. This is a uniqueness proof with no numerical continuation step.

## 4. A supplied width count gives a finite generic bound

Fix the reference and a cap $k\ge1$. Absorb the gain. Pad missing terms by zero coefficients. The competitor parameters are $p\in(0,\infty)^k\times\mathbb R^k$ with dimension $d=2k$. The cumulative difference $Z(p,t)$ has continuous parameter derivatives and time derivatives of all orders jointly for $t>0$. On a compact parameter box Gaussian width derivatives are uniformly bounded in space. The same heat expansion as above holds for those derivatives and time derivatives on smaller complex disks.

For a competitor other than the reference up to sign, every positive zero has finite multiplicity by the preceding argument. Suppose it matches at $m>d$ active times. At zero $t_i$ of multiplicity $j_i\ge1$, set $D_i=\partial_t^{j_i-1}Z$. Then $D_i(p,t_i)=0$ and $\partial_t D_i(p,t_i)\ne0$. Work separately for each multiplicity tuple. Cover the tuples of parameters and times by countably many small rational boxes where every $|\partial_t D_i|$ is bounded below by a positive constant and every parameter gradient is bounded above. These boxes exist by continuity.

On the solutions of these equations inside one such box, two time tuples obey
$$
 |t_i-t_i'|\le C\|p-p'\|
$$
by the mean value theorem in time and then in parameters. Cover the bounded parameter box by $O(\epsilon^{-d})$ small cubes of side $\epsilon$. The time tuples above each cube lie in a box of side $O(\epsilon)$. Their total $m$-volume is at most $O(\epsilon^{m-d})$, tending to zero. Countably many boxes and multiplicities still give measure zero.

Thus almost every choice of **$2k+1$** timestamps in $(0,2)$ rules out every nonmatching profile at once when the displays are the reference's exact ones. If all possible widths come from a known list of $k$ entries, the same proof with coefficients alone gives $k+1$. These statements give no prescription for a specific good tuple or noise tolerance. [The finite obstruction](finite.md) shows that fewer than $k$ readings cannot certify the reference band with $k$ arbitrary widths. For $k=1$, a single reading is insufficient by scaling and the [two-mark guarantee](single.md) suffices.

## 5. Any fixed positive tolerance defeats the full record with just two widths

Take $B+G_M$ with $G_M=(C/M)e^{-q/M^2}$ as in [the finite proof](finite.md). Both strengths are positive. The loaded reference has a positive minimum on the compact contact region through time 2 by comparison with the free formula. The added field lies between zero and $C/M$ there. Accordingly, all cumulative levels satisfy simultaneously
$$
 Y_B(t)\le Y_{B+G_M}(t)\le (1+C'/M)^2Y_B(t).
$$
For any fixed positive relative tolerance, a sufficiently large $M$ makes **the exact reference record itself** admissible for the wrong flow throughout. They both report zero initially. The same remote speed comparison rules out the band. This does not require the measurement errors to fluctuate rapidly or to be independent. It allows any error path within the prescribed envelope. A single constant calibration factor alone is a different constraint.

Even in the topology of exact finite prefixes, a sequence of wrong answers matches longer and longer prefixes. The [layer check](Infinite.lean) proves that the target can decode from the entire stream while no neighborhood of acceptance among reachable streams is sound at the reference. The two-width argument is stronger in a different direction. It gives uniform relative closeness through the entire active interval.
