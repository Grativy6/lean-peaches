# What survives one part per million?

[Example](README.md) · [Exact crossing](threshold.md) · Rational comparisons · [Upper example](escape.md)

Use the fixed lags $x=21/16,\ y=77/16$. Write $B$ for the two-term equality solution at the specified pressure time $s=0$ or 1. Let $F$ be any finite signed mixture and $H=F-B$. Assume true values satisfy
$$
 P_s(F)\le(1+\epsilon)/256,\qquad
 T(F)\ge(1-\epsilon)/16,\qquad \epsilon=10^{-6}.
$$
These are one-sided relative tolerances with exact observation times. From [the square identity](threshold.md), also checked in [rounded_cost](Opposite.lean),
$$
 P_s(H)\le3\epsilon/256=\rho^2,\qquad
 \|H(s,\cdot)\|_{L^2(dq)}\le\sqrt2\,\rho .
$$

## Near the band

For $\tau=3-s$, the angular factor is the four-dimensional Gaussian average
$$
 H(3,r^2)=\mathbb E H(s,|r e_1+Z|^2),\qquad Z\sim N(0,\tau I_4).
$$
This follows by integrating each exponential, completing the square in each coordinate. Let $k_r$ denote the density of the squared radius and $G_r=r k_r$. Conditioning on two coordinates bounds $k_r\le1/(2\tau)$, since the two remaining Gaussian coordinates give at most $1/(2\pi\tau)$ times the area of the relevant annulus. Thus
$$
 |V_H(r)|\le r\rho/\sqrt\tau,\qquad
 |V'_H(r)|\le(\rho/\sqrt\tau)\sqrt{1+r^2/\tau}.
$$
For the second bound differentiate the translated Gaussian density. The multiplier for signed speed is $1+rZ_1/\tau$, with second moment $1+r^2/\tau$. Apply Cauchy to the original angular factor and this multiplier. The finite Gaussian sums justify differentiation. This uses the same heat representation as the [two-radius calculation](../paired-error/README.md).

For the nominal solution the signed derivative is $A e^{-q/(2v)} S(q)$ with $q=r^2$ and [the earlier notation](threshold.md). Both clocks satisfy
$$
 S'(q)\le -1/v+z(1/u+w)<0 \qquad(q\ge0).
$$
Indeed the differentiated second term is $z e^{-wq}(1/u+w-wq/u)$. The displayed bound holds also when the bracket is negative.

**Pressure at 0.** For $0\le r\le3$ the nominal derivative is at least its value at 3, greater than 0.000189. The absolute derivative error is less than 0.000126. Signed speed starts at zero and increases strictly through 3. The value at 3 is beaten just to its right. By continuity and decay, every fastest radius is beyond 3, with no component cap.

**Pressure at 1.** At radius 3 the signed speed exceeds 0.04053. On $[3,4]$ the nominal derivative is at most $A e^{-16/(2v)} S(9)<-0.000504$. The absolute derivative error is below 0.000230. The speed stays positive because even the nominal value at 4 exceeds $4\rho/\sqrt2$. Every point of this closed interval is beaten by a point just left of 3. On $[0,1]$ and $[4,12]$, the nominal peak lies outside the corresponding interval, so the largest nominal speeds there occur at 1 and 4 respectively. Adding the absolute error gives bounds of 0.021 and 0.036. All comparisons are checked in [bounds.py](bounds.py).

## From 12 to 60,000

At $s=1$, the four auxiliary coordinates have variance 2. When $Z_1\ge-r/2$, conditioning on the other coordinates and changing variable from $Z_1$ to squared radius gives a density bound $1/(2\sqrt\pi r)$. On the remaining event the other coordinates supply a density at most $1/4$, and $\Pr(Z_1<-r/2)\le e^{-r^2/16}$ by the Gaussian exponential moment. Thus
$$
 k_r\le\frac1{2\sqrt\pi r}+\frac14 e^{-r^2/16}<1/r\quad(r\ge12).
$$
Here $r e^{-r^2/16}$ decreases on this range. Since $\int k_r=1$, the speed error is at most $\sqrt{2r}\,\rho$. The nominal speed is decreasing and less than 0.00001 at 12. Their sum remains below 0.038 through 60,000. This exclusion has used no component count yet.

## Beyond 60,000

Assume $F$ has at most **221,475 distinct starting widths**. Its residual $H$ then has at most $m=221477$. For a sum of at most $m$ real decaying exponentials the [earlier contour estimate](../width-gap/contour.md) gives
$$
 t|f(t)|^2\le C\int_0^\infty f^2,\qquad C<71018.
$$
For clarity, this substitution uses the general estimates before the earlier 4,601-term example. Take $b=222243,\ h=b/(b-m)=b/766$ and $\ell(y)=\log(4y)+0.8+1/(4y)$. The bound is
$$
 C\le b/\pi+
 \frac{\ell(b)+h\ell(766)}{\pi^2}
 +\frac{1+h+(1+h^2)/(2b)}{2\pi^2}.
$$
Using 13.7 and 8.03 as upper bounds for the two logarithms gives less than 71017.955.

Split the $L^2(dq)$ norm of $H(1,\cdot)$ at $q=256$ into $U,W$. Then $U^2+W^2\le2\rho^2$. At $r_0=2.92588$ the kernel has norm at most $r_0/2<1.5$. Above 256 its norm is below $10^{-8}$, since this event requires $|Z|>13$ and the four-dimensional tail is $(1+169/4)e^{-169/4}$. Use $k_r\le1/4$ to pass from probability to squared norm.

For $r\ge60000$, the contribution to the speed error from $q\le r^2/2$ is at most $10^{-16}\sqrt2\,\rho$. Indeed the event requires $Z_1<-r/4$, giving kernel norm at most $(r/2)e^{-r^2/128}$. For $q>r^2/2$, apply the contour bound to $f(t)=H(1,256+t)$. This gives
$$
 |H(1,q)|\le \sqrt{71018}\,W/\sqrt{q-256},\qquad
 \frac{q}{q-256}<1.00000015 .
$$
By Cauchy,
$$
 r^2\left(\int k_r(q)q^{-1/2}\,dq\right)^2
 \le r^2\int k_r(q)q^{-1}\,dq=1-e^{-r^2/4}\le1 .
$$
For the identity integrate $\mathbb E e^{-t|re_1+Z|^2}=(1+4t)^{-2}e^{-tr^2/(1+4t)}$ over $t\ge0$. Consequently the main part of the distant speed error is at most $\sqrt{71018\cdot1.00000015}\,W$.

The nominal distant speed is below $10^{-16}$. Comparing both errors against the same pressure budget proves
$$
 V_F(r_0)-|V_F(r)|\ge
 V_B(r_0)-10^{-16}
 -\sqrt2\,\rho\left(\sqrt{2.25+71018\cdot1.00000015}+10^{-8}+10^{-16}\right)
 >3\cdot10^{-7}.
$$
This excludes all remaining exterior radii. A continuous decaying speed with a positive interior value attains a maximum. All maxima lie in $(1,3)$.

This part combines hand estimates and outward arithmetic. The full one-ppm count is not a Lean theorem. The [opposite construction](escape.md) puts the possible first failure within 1,647 counts.
