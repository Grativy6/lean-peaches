# The energy guarantee

[Human result](README.md) · [Heat kernels](heat.md) · All 19 intervals · [Conditional Lean steps](EnergyPrice.lean)

## Fix the pressure and turn allowances

Use the norms and heat operator of [the kernel note](heat.md). The pressure time is 1. For lags $x=21/16,\ y=77/16$, write $E_h(q)=e^{-q/(2h)}$, $K=E_y-E_x$, and let $B_1=K/16$. The physical flow $B$ has [the two starting widths](../fixed-clock/threshold.md) $61/8,5/8$. In the unweighted norm, $\|K\|_0^2=2$ and the signed turn is $\langle F_1,K\rangle_0/2$.

Write $\epsilon=10^{-6}$, $z=1-\epsilon$, $H=F_1-zB_1$. For true pressure at most $(1+\epsilon)/256$ and true turn at least $z/16$,
$$
 \langle H,B_1\rangle_0\ge0,\qquad
 \|H\|_0^2\le b_0=(3\epsilon-\epsilon^2)/128 .
$$
This follows by expanding the pressure around $zB_1$. The [previous count-independent argument](../fixed-clock/rounded.md) already excludes exterior maxima through 60,000. Only its portion through that radius is used here. No limit on the number of terms is needed.

## A near point and preliminary exclusions

At the fixed inner radius $s=2.92588$ set $m=V_B(s)$ and $G_s(q)=s q K_2(s^2,q)$. Define the perpendicular component
$$
 g=G_s-128m B_1,\qquad c_0=0.059417 .
$$
The [earlier moment identity](../paired-error/README.md) gives
$$
 \|G_s\|_0^2=\frac{s^2}{64} e^{-s^2/4}
 \left[(4+s^2/2)P_0(t)+4tP_0'(t)\right],\qquad t=s^4/64 .
$$
Here $P_0$ is the series in [heat.md](heat.md). As $\langle G_s,B_1\rangle_0=m$ and $\|B_1\|_0^2=1/128$, the [outward checks](../../EVIDENCE.md) give $\|g\|_0^2=\|G_s\|_0^2-128m^2<c_0$. Thus
$$
 V_F(s)\ge z m+\langle H,g\rangle_0
 \ge z m-\sqrt{b_0c_0}>0.04076172.
$$

Any competitor of radius $60000\le R\le700000$ has speed at most
$$
 10^{-30}+\sqrt{b_0g_4(R+10/R)}<0.040452
$$
using $F_1=zB_1+H$, the nominal tail and $J_1$ in [the moment bounds](heat.md). The constants $g_d=1/(2\sqrt{2\pi d})$ are distinct from the vector $g$. For $R\ge745000$ the initial energy alone bounds the speed by
$$
 \sqrt{\frac{2\cdot23764}{\pi}\frac{g_6}{R}}<0.04067
$$
as long as $E(F)\le23764$. This wider cap makes the radius exclusions applicable to the later counterexample too.

## Put both times in one comparison

Now assume $E(F)\le E_0=23763.9355$ and $700000\le R\le745000$. Use a test profile $Q$ at time zero given by the 12 widths and strengths in [joint.py](joint.py). Every width exceeds 2, so $Q=T_1 Q_-$ for the same strengths at widths reduced by 2. Put $C(q)=qQ_-(q)$. Symmetry and composition yield
$$
 \langle F_0,Q\rangle_1=z\langle B_0,Q\rangle_1+\langle H,C\rangle_0 .
$$
These test coefficients were selected to capture some of the energy already required at the center. Only their following checked inequalities matter:
$$
 \frac\pi2\big(2z\langle B_0,Q\rangle_1-\|Q\|_1^2\big)>0.2947,
 \qquad \|C\|_0<800 .
$$
For terms of widths $u,v$ with unit strengths, the initial inner product is $1/(u+v)^2$. The contribution to $\|C\|_0^2$ is $2(u-2)(v-2)/(u+v-4)^3$. The calculations use all signed cross terms.

Set
$$
 A=2(E_0-0.2947)/\pi,\quad b=\sqrt{A/b_0},\quad
 U=F_0-Q,\quad W=H+C/b^2 .
$$
Expanding and canceling the cross terms gives
$$
 \|U\|_1^2+b^2\|W\|_0^2\le D=2A+800^2/b^2.
$$
This is [centered](EnergyPrice.lean) with weight $b^2$.

## Represent the far speed twice

Let $L_t(q)=R K_t(R^2,q)$. For any chosen combination $Y$ of these functions put $X=L_3-T_1Y$. The true distant speed with its sign is exactly
$$
 V_F(R)=\langle X,F_0\rangle_1+\langle qY,F_1\rangle_0 .
$$
Suppose some sign $\sigma\in\{-1,1\}$ has $\sigma V_F(R)\ge V_F(s)$. Substitute $U,W$ and the near bound. All terms coupling $X,Y$ to the fixed central profiles are covered by [the small cross-term estimate](heat.md). The remaining fixed inner product obeys $|\langle g,C\rangle_0|<0.245\cdot800$. Hence
$$
 p=z m-\frac{0.245\cdot800}{b^2}-10^{-29}
 \le \langle \sigma X,U\rangle_1+\langle \sigma qY-g,W\rangle_0 .
$$
Cauchy in the sum of the two spaces requires
$$
 p^2\le D\left[\|X\|_1^2+
             \frac{\|qY\|_0^2+c_0+10^{-30}}{b^2}\right].
$$
[shift_back, two_costs and exclude](EnergyPrice.lean) check the algebra of this step.

## Cover every remaining radius

Put $h=b/R$. Its entire range is inside $[1.078,1.149]$. On each panel choose one polynomial
$$
 p_l(t)=\sum_{j=0}^{10}\frac{l^j(1/2-t)^j}{(1+l/2)^{j+1}},
 \qquad l=(\text{panel midpoint})^2.
$$
Use the coefficients $v_i$ of $l p_l(t)$ in $Y=\sum v_i L_{4+2i}$. Then $X=L_3-\sum v_i L_{5+2i}$. The polynomial was motivated by $1/(1+lt)$. No convergence assumption is needed. This is an exact split for any coefficients.

From the [pair bounds](heat.md) compute constants $a,c$ valid on the entire radius range with $R\|X\|_1^2\le a,\ \|qY\|_0^2/R\le c$. The necessary inequality becomes
$$
 ha+c/h\ \ge\ b p^2/D-(c_0+10^{-30})/b.
$$
The right side exceeds **0.0441994762100**. Every panel uses fixed $a,c\ge0$. The left side is convex for $h>0$, so its endpoint maximum bounds the entire panel. [cover](EnergyPrice.lean) proves this implication by clearing denominators. The 19 adjacent closed panels have upper bounds below **0.044199476**. Thus neither sign can beat or tie the inner point.

Combining the radii proves that every fastest radius belongs to the open band. The comparison through 60,000 may use a different inner point. Only one better inner point per exterior competitor is needed.
