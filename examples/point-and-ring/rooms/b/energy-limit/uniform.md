# A finite guarantee for all allowances through one ppm

[Result](README.md) · [Threshold proof](closure.md) · [Checked panels](../../EVIDENCE.md)

## Notation

The [original experiment](../fixed-clock/threshold.md) uses an unforced, finite signed mixture of positive-width Gaussian swirls at viscosity $1/2$. Write $F=F_0,\ F_t=T_tF$, where $T_t$ is heat evolution in the four auxiliary coordinates. The norm $\|\cdot\|_j$ uses $y^jdy$ on squared radius $y$. The energy at the start and the two observations are
$$
 E=\frac\pi2\|F\|_1^2,\qquad P=\frac12\|F_1\|_0^2,\qquad
 T=\frac12\langle F_1,K\rangle_0,
 \quad K(y)=e^{-y/(2\cdot77/16)}-e^{-y/(2\cdot21/16)} .
$$
The zero-error flow $B$ has $B_1=K/16$. Write $V_F(r)=rF_3(r^2)$. Its absolute value is the speed. For $B$ the maximum is $M$ at radius $s_*$, as [previously checked](../../EVIDENCE.md).

For $0\le p,d\le10^{-6}$, not both zero, assume
$$
 P\le(1+p)/256,\qquad T\ge z/16,\qquad z=1-d.
$$
Let
$$
 \eta=\frac{p+2d-d^2}{128},\quad
 \eta_0=\frac{3\cdot10^{-6}-10^{-12}}{128},\qquad
 t=\eta/\eta_0\in(0,1].
$$
The residual $H=F_1-zB_1$ satisfies $\langle H,B_1\rangle_0\ge0$ and $\|H\|_0^2\le\eta$. The local comparisons through radius 60,000 hold under the larger one-ppm allowances. Define $E_*(p,d)$ to be the infimum of initial energy over the flows that have some fastest radius outside $(1,3)$.

**Uniform bounds**
$$
 23763.6\ \le t E_*(p,d)<23764.2 .
$$
Any outside competitor costing at most $23764.2/t$ has its exterior fastest radius $R$ in
$$
 720000<tR<737000.
$$
At $p=d=10^{-6}$ the [earlier energy interval](../energy-cost/README.md) is sharper. Its refinement to 720,000–735,000 uses the initial-energy correction of that proof at a cap of 23,764.

## Exclusion

Use the [three moment bounds](../energy-cost/heat.md) and [two-time comparison](../energy-cost/lower.md). This version needs no initial test profile $Q$. Put $r=tR$. For any scaled cap $L\le23764.2$ the elementary pressure and energy bounds first place a competing exterior point in $700000<r<745000$. Indeed, for $R\ge60000$ its squared pressure contribution is bounded by $\eta_0 g_4(r+10/60000)$, and the energy-only squared estimate is $2L g_6/(\pi r)$. The nominal tail in the first test is below $10^{-30}$. Here $g_j=1/(2\sqrt{2\pi j})$.

Let $A=2L/\pi,\ b=\sqrt{A/\eta_0},\ h=b/r$. Take the same polynomial split $X=L_3-T_1Y$ used in [the earlier estimate](../energy-cost/lower.md), where $L_j(y)=R K_j(R^2,y)$ denotes the heat representer with actual radius $R$. On each fixed panel the same computed coefficients $a,c$ give $R\|X\|_1^2\le a,\ \|yY\|_0^2/R\le c$, since $R\ge700000$.

Cauchy uses weight $(b/t)^2$ on the time-one space, so the combined squared input norm is at most $2A/t$. Write $m=V_B(2.92588)$, $z_0=1-10^{-6}$ and $c_0=0.059417$, the earlier bound for the center vector after projecting out the measured turn. The comparison requires
$$
 ha+c/h\ \ge\ \frac{b(z_0m-10^{-30})^2}{2A}
               -\frac{c_0+10^{-30}}{b}.
$$
The last term is conservative because the exact center contribution contains an extra factor $t\le1$. [range_check.py](range_check.py) uses convexity on each interval. At $L=23763.6$ all 13 panels through $1.078\le h\le1.149$ fail the necessary test. At $L=23764.2$ the four outer panels exclude $r\le720000$ and $r\ge737000$.

## Attainment below the upper allowance

Use the [same upper construction](../energy-cost/upper.md) with central profile $zB$, scaled radius $r=730739$, physical radius $R=r/t$, and the degree-10 polynomial $p_{1.20882}$ there. Project the remote part to zero turn as before. Use amplitude $\alpha/t$ for $\alpha\in[741606.7,741606.8]$.

If $a,b_-,b_+,c$ are the moment bounds there, the remote squared time-one norm divided by $t$ is bracketed by $\alpha^2 b_\pm/r^3$. Its initial energy multiplied by $t$ is bounded by $\pi\alpha^2a/(2r)$, and the remote speed by $\alpha c/r$ from below. The initial central cost multiplied by $t$ is at most 0.298. The moment errors in the code use the whole half-line $R\ge730739$. All cross terms with central profiles remain negligible after scaling. In the tail bound $t^{-j}e^{-700000^2/(120t^2)}$ is increasing on $(0,1]$ even for $j=100$, well beyond the powers needed here.

The enclosures give a scaled energy below 23764.172 and a strict speed advantage greater than $1.98\cdot10^{-8}$ over the inner disk. The two endpoint pressure tests straddle $\eta_0$ after division by $t$. The finite approximation and intermediate-value argument applies for each fixed $t$ and matches both budget endpoints exactly. It does not require a common count for all tolerances.

The same exclusions apply in the closure of the initial Gaussian span in $\|\cdot\|_1$, by continuity of the heat observations. [The closure proof](closure.md) specifies how that larger space is used.
