# From a pressure error to a speed error

[Summary](README.md) · [Competing examples](counterexamples.md) · [Verification](MAP.md)

## The measurement

Use [Work’s signed solutions](../../../total/Coaxial.lean) of viscosity $1/2$. Write $q=r^2$,
$$
 F(t,q)=\sum_i \frac{c_i}{(a_i+2t)^2}e^{-q/(a_i+2t)},\quad a_i>0.
$$
The reference $B$ has one term, $a=2,c=1$. Tangential speed with its sign is $rF(t,r^2)$. Put $H=B-F$,
$$
 D_t(F)=\frac12\int_0^\infty F(t,q)^2\,dq,\quad I(F)=\int_1^3 F(t,0)\,dt.
$$
The center pressure deficit relative to infinity is $D_t(F)$. The [pressure identity](../pressure/argument.md) gives
$$
 D_1(H)=D_1(F)+1/256-I(F)/8 .
$$
Consequently $D_1(F)\le(1+e)/256$ and $I(F)\ge(1-d)/16$ imply $D_1(H)\le(e+2d)/256$.

These are bounds on true values. For two worlds that can each deviate from the same displayed readings, first add the two error allowances when bounding their difference.

## How the error travels

For any signed mixture let $u_i=a_i+2t$. The [pressure pairing](../../../total/PressureNorm.lean) and its derivative are
$$
 D_t(F)=\sum_{ij}\frac{c_i c_j}{2u_i u_j(u_i+u_j)},\qquad
 D'_t(F)=-F(t,0)^2-2\sum_{ij}\frac{c_i c_j}{u_i u_j(u_i+u_j)^2}.
$$
The last double sum is nonnegative. By Work's [energy formula](../../../total/MixedEnergy.lean) it is $2/\pi$ times the energy of a mixture with coefficients $c_i/u_i$, evaluated at that instant. This sign also holds for the difference, so $D_3(H)\le D_1(H)$. [Lean proof](../../../total/WidthDecay.lean)

## Route 1 · Bound the count

Let $V$ be spanned by $m$ continuous, square-integrable functions on the positive half-line, closed under shifts $f(x)\mapsto f(x+u)$ for $u\ge0$. There is a common nonnegative envelope $K$ with
$$
 |f(x)|^2\le K(x)\int_0^\infty f^2,\qquad \int_0^\infty K\le m .
$$
Indeed take a square-integrable orthonormal basis and sum its pointwise squares. Cauchy–Schwarz proves the inequality, and the integral counts the basis elements. Continuity removes any ambiguity from equality almost everywhere. [RadialSpan](../../../total/RadialSpan.lean) proves this directly by projecting off one column at a time, including zero columns.

Now fix $q>0$. For each $x\in(0,q]$, use the envelope on $f(\cdot+q-x)$ at $x$. The value is always $f(q)$, and the shifted squared integral never exceeds the original one. Integrate the resulting inequality in $x$. This gives
$$
 \boxed{q |f(q)|^2\le m\int_0^\infty f^2}.
$$
At $q=0$ this is immediate. A sum of exponentials stays in the same span after every shift. If $F$ has at most $N$ widths, $H$ needs at most $N+1$ since the reference contributes one. Repeated widths can be combined. At time 3,
$$
 qH(3,q)^2\le 2(N+1)D_3(H)
 \le \frac{(N+1)(e+2d)}{128}.
$$
For $(N+1)(e+2d)\le1/3000$ this is at most $1/384000$.

The reference peak speed is $M=1/(32\sqrt{\exp(1)})$. Since $1/384000<(0.09M)^2$, the signed speed error is everywhere below $0.09M$. [PressureBand](../../../total/PressureBand.lean) proves the bound and connects it to the board's peak predicate.

## Route 2 · Bound the shape

Instead suppose $F(3,q)$ is nonincreasing for $q\ge0$. This holds in particular if every $c_i\ge0$. Take the relative tolerance $10^{-6}$ on each reading. Then $D_3(H)\le3/256000000$.

For each $q>0$, the intervals $(31q/32,q]$ and $(q,33q/32]$ each contain a point $x$ with $\sqrt q\,|H(3,x)|<0.05M$. Otherwise a single interval contributes at least $(0.05M)^2/32$ to the squared integral, which exceeds $2D_3(H)$.

For either such point the reference changes by at most $0.04M$ in the same units. In detail,
$$
 \sqrt q\,|B(3,x)-B(3,q)|
 \le \sqrt q\, B(3,31q/32)\, q/256
 \le 1.5M/(15\exp(1))<0.04M.
$$
The first inequality uses $1-e^{-v}\le v$ at a nonnegative separation. The second factors $B(3,31q/32)=B(3,q/2)e^{-15q/256}$, then uses $\sqrt q\,B(3,q/2)\le\sqrt2 M$ and $v e^{-v}\le e^{-1}$.

By monotonicity the candidate at $q$ lies between its values at the two selected points. This again puts the signed speed error strictly below $0.09M$. [OrderedSpeed](OrderedSpeed.lean) checks this argument including the nonnegative-coefficient case.

## Why every fastest radius is captured

Outside the open interval $1<r<3$, the reference speed is below $0.82M$ by [Work's two edge estimates](../../../total/BandMargin.lean). Hence the candidate absolute speed there is below $0.91M$, while at radius 2 it exceeds $0.91M$. Continuity on the compact bracket gives a maximum there, and the strict comparison excludes both edges and everything beyond them. This proves existence and the statement about **all** maximizers. It does not force an exact peak at 2.
