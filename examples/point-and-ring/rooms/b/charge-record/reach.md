# Two charges, one radius test

[Statement](README.md) · [Shape proof](geometry.md) · [Converse](escape.md) · [Checks](MAP.md)

## Same apparatus for every world

Use the [coaxial family](../../../total/Coaxial.lean) in the plane. Write $q=r^2$ and $u=(-y,x)F(t,q)$. Use the angular factor $F$ itself, equal to $f/4$ in the [thin collector notes](../annulus/ceiling.md). At viscosity $1/2$, with pressure derivative $p_q=F^2/2$ and force $-\gamma(t,r)u$, the angular equation and physical energy are
$$
 F_t=\mathcal L F-\gamma F,\qquad \mathcal L=2q\partial_{qq}+4\partial_q,\qquad
 E(F)=\frac\pi2\int_0^\infty qF^2\,dq.
$$
The mechanical work is $\pi\iint q\gamma F^2\,dq\,dt$. Take bounded measurable nonnegative radial loads, prescribed in advance, with the mild solution. All initial fields are finite real sums of $e^{-q/a}/a^2$ with $a>0$. Their speed is $r|F|$. For a single unloaded unit term, replace $a$ by $a+2t$ and obtain energy $\pi/[8(a+2t)^2]$. Write $B(t,q)$ for the free term with $a=2$, $E_* = E(B_1)=\pi/128$.

The free operator is heat convolution $S_d$ in four auxiliary dimensions, with variance $d$ in each coordinate. Radial volume there is $\pi^2 q\,dq$. For nonnegative initial data the loaded propagator lies between $e^{-\Gamma}S_d$ and $S_d$, where $\Gamma$ integrates the spatial upper rate over the interval. Indeed, multiply the solution by the exponential of that integrated upper rate. The new potential is nonnegative. Iterating its heat integral equation gives a positive series bounded by the exponential series, proving the lower estimate. Subtracting the original nonnegative sink from the free evolution gives the upper estimate. Splitting signs gives
$$
 |(S^\gamma-S)g|\le(1-e^{-\Gamma})\,S|g|.
$$
The same comparison gives decay at infinity and the integral equation gives spatial continuity at positive times. In particular the terminal absolute speed has a maximum.

## The two pulses

Let $R=200$, $W(q)=(1+q/R^2)^{-1/2}$, $a=1.95^2,\ b=2.05^2$. Fix $0<\eta\le1$. Define a known unloaded benchmark
$$
 I=\eta \pi\int_{1.75}^{1.76}\int_a^b qB(t,q)^2\,dq\,dt,\qquad
 \beta=I/E_* .
$$
At unit strength $I$ is about $0.000012759805273$ and $\beta$ about $0.000519881237$. The calculation uses
$H(x,u)=(1/u+1/x)e^{-2x/u}$.
With $J(x)=H(x,5.52)-H(x,5.5)$, direct integration gives $I=\eta\pi[J(a)-J(b)]/8$. [Intervals](ledger.py) · [Direct integration](direct.py)

| Time | Rate $\gamma$ | Work during stage |
|---|---|---|
| 0.99 to 1 | $50\beta W(q)$ | $A$ |
| 1.75 to 1.76 | $\eta\,\mathbf 1_{[a,b]}(q)$ | $D$ |
| Otherwise | Zero | Zero |

Both $A$ and $D$ use the loaded velocity. The known benchmark $I$ is never credited as work. If $h$ is as in the positive case of the [statement](README.md), there is $c>0$ with $h(r)\ge c/(1+r)$. This follows from the positive lower limit on the tail and monotonicity on the compact part. Since $(1+r)W\le1+R$ and $(1+r)\mathbf1_{[a,b]}(r^2)\le3.05$, a common sufficiently small positive $\eta$ fits both rates under $h$.

## Why the first payment controls later risk

Write $E_W(F)=(\pi/2)\int qWF^2\,dq$. A direct derivative gives
$$
 \mathcal L W=-\frac{(4R^2+q)W}{2(R^2+q)^2}<0.
$$
Hence $S_d W\le W$ by integrating $S_s\mathcal LW$ from 0 to $d$. Positivity and the unit mass of the free heat kernel imply $|S^\gamma g|^2\le S|g|^2$ by Cauchy. Move $S$ onto $W$ by symmetry. This proves that $E_W$ cannot increase even for signed data. Thus
$$
 A=100\beta\int_{.99}^1 E_W(F_t)\,dt\ \ge\ \beta E_W(F_1).
$$
For $A>0$ use $s=\sqrt{A/I}$. Then $E_W(F_1/s)\le E_*$. This is an inferred bound. The reader never needs to know the value of $s$.

For the reference, $A>0$ and $A\le\beta E(B_{.99})=I/.995^2$. The first dose is at most $\beta/2$, the second at most .01. Consequently $D\ge (1-.001)\cdot .99^2 I > .979 I$, since $\beta<.001$, $e^{-\beta}\ge1-\beta$, $e^{-.01}\ge.99$. This gives $D/A\ge .969$.

## What gets recorded

Let $g>0$ include conversion efficiency and gain. There is no prior charge, leakage, draw between readings or saturation. The displays are independently constrained by
$$
 .997gA\le Y_1\le1.003gA,\qquad
 .997g(A+D)\le Y_2\le1.003g(A+D).
$$
For the reference $Y_2/Y_1\ge (.997/1.003)(1+.979\cdot .995^2)>1.95745$. Conversely, if $Y_1>0$ and $200Y_2\ge391Y_1$, then $A>0$ and
$$
 D/A\ge(391/200)(.997/1.003)-1>.94330>.94.
$$
On the second rectangle let $d\mu=s^2\eta\pi q B^2\,dq\,dt$ and $u=F/(sB)$. Then $\int1\,d\mu=A$ and $\int u^2\,d\mu=D$. Since $.969^2<.94$, at some contact $|u|>.969$. The [geometric estimate](geometry.md) now proves the band. This argument needs neither the contact position nor the sign as a third report.

**With a supplied energy cap.** Omit the first pulse, assume $E(F_1)\le E_*$ and set $s=1$. In calibrated mechanical units, one report $y$ of $D$ with absolute error at most $.02 I$ passes at $y\ge.96 I$. The reference has $D\ge.99^2 I$, and a passing candidate has $D\ge.94 I$. The same contact and geometry proof applies with $W=1$.

## Two exact final levels and two different earlier marks

For a free unit Gaussian of width $a_0$ at time zero, the $q$-mean under the time-one energy density is $u_0=a_0+2$. Since $W\ge 1-q/(2R^2)$, the first payment satisfies
$$
 A/I\ge .999(1-u_0/(2R^2))(4/u_0)^2.
$$
This follows by applying the lower heat comparison at time 1 to the weighted energy. For the reference $D\le I$, so $.4997<A/(A+D)<.5079$. For $a_0=100$, the free angular ratio on the ring gives
$$
 D/I\le (5.52/103.5)^4 e^{2b(1/5.5-1/103.52)} .
$$
It follows that $A/(A+D)>.978$. For the other edge of the mark, $A/I\le(4/101.98)^2$ by the energy at .99. Comparing the broad field from below on the ring gives
$$
 D/I\ge .979 (5.5/103.52)^4 e^{2a(1/5.52-1/103.5)}
 > .979 (5.5/103.52)^4\cdot 3.65.
$$
The exponent exceeds 1.3 and the exponential series through degree six at 1.3 exceeds 3.65. These rational bounds give $A/(A+D)<.982$. At time 3, speed at $\sqrt{53}$ in this broad example is at least $.989\sqrt{53}\,e^{-1/2}/106^2>3/106^2$, which beats every radius through 3. The broad example fails the target.

Scale the wide initial field by the square root of the ratio of reference to wide total work. Linearity of the loaded angular equation and homogeneity of work give exact equality of the final charges. The first fractions and peak locations are unchanged. One can instead scale to match just the first reading. A common error factor on the matched display preserves equality.

In fact one prescribed cumulative reading never suffices for the uncapped problem. For any bounded schedule of height $H$ up to time 3, choose a Gaussian so broad that $e^{-3H}\sqrt{(a_0+6)/2}\,e^{-1/2}>3$. The comparison just used still puts its fastest radii outside. Every positive Gaussian pays positive work whenever the load has positive time-area measure before the reading. Match by scaling. With zero measured work the whole class agrees already. This argument applies to a guarantee required to accept the reference and to fixed linear passive loads.
